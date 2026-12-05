#!/usr/bin/env python3
"""Export offline IDA Pro recovery hints (``ida-hints.json``) consumed by Cpp2IL.

The script supports two execution modes and both produce the same JSON document,
keyed by virtual address:

* **Direct IDAPython mode** -- run inside IDA Pro through ``File -> Script file...``
  or headless with ``idat64 -A -S"utils/export_ida_hints.py [output.json]"``.
  The output path comes from ``idc.ARGV[1]``, then ``CPP2IL_IDA_HINTS_OUT``, then
  ``ida-hints.json`` next to the database.
* **External MCP mode** -- run from a regular Python 3.10+ interpreter and drive a
  running ``ida-mcp`` HTTP/SSE server. The script opens a disposable copy of the
  database so the original ``.i64``/``.idb`` is never modified.

The extracted sections are ``functions`` (start -> end), ``noreturn``,
``switches``, ``icallThunks`` and ``symbols``.
"""

from __future__ import annotations

import argparse
import inspect
import json
import os
import shutil
import sys
import textwrap
import urllib.error
import urllib.request
from pathlib import Path

try:  # Direct mode marker: only present when the script runs inside IDA Pro.
    import idaapi  # noqa: F401

    _IN_IDA = True
except ImportError:
    _IN_IDA = False

DEFAULT_MCP_URL = "http://127.0.0.1:8737/mcp"
MCP_CLIENT_INFO = {"name": "cpp2il-ida-hints-exporter", "version": "1.0"}
SUMMARY_KEYS = ("functions", "noreturn", "switches", "icallThunks", "symbols")


def export_hints(out_path):
    """Scan the database loaded in the current IDA instance and write ``out_path``.

    The body deliberately imports the IDAPython modules locally: the same source
    text is shipped verbatim to a remote IDA session by the MCP mode, where those
    modules resolve inside IDA rather than in the calling interpreter.
    """
    import json

    import ida_bytes
    import ida_funcs
    import ida_idp
    import ida_nalt
    import ida_ua
    import idaapi
    import idautils
    import idc

    try:
        import ida_ida
    except ImportError:  # Very old IDA builds expose the flags through idaapi only.
        ida_ida = None

    # Register names need the address size; keep the documented 8-byte default.
    ptr_size = 8 if (ida_ida is not None and hasattr(ida_ida, "inf_is_64bit") and ida_ida.inf_is_64bit()) else 8

    icall_ea = idc.get_name_ea_simple("il2cpp_resolve_icall")
    icall_caller_funcs = set()
    if icall_ea != idc.BADADDR:
        for xref in idautils.CodeRefsTo(icall_ea, 0):
            func = ida_funcs.get_func(xref)
            if func:
                icall_caller_funcs.add(func.start_ea)

    managed_eas = {ea for ea in idautils.Functions() if "$$" in idc.get_name(ea)}

    functions = {}
    noreturn = []
    switches = {}
    icall_thunks = {}
    symbols = {}

    for f_ea in idautils.Functions():
        func = ida_funcs.get_func(f_ea)
        if not func:
            continue

        end_ea = func.end_ea
        if func.tailqty > 0:
            it = ida_funcs.func_tail_iterator_t(func)
            ok = it.first()
            while ok:
                chunk = it.chunk()
                if end_ea <= chunk.start_ea <= end_ea + 64 and chunk.end_ea > end_ea:
                    end_ea = chunk.end_ea
                ok = it.next()

        if f_ea in managed_eas:
            # IL2CPP functions frequently end in a tail chunk that IDA leaves out of
            # the owning function, so follow the contiguous code past ``end_ea``.
            changed = True
            while changed:
                changed = False
                branch_targets = set()
                for head in idautils.Heads(f_ea, end_ea):
                    insn = ida_ua.insn_t()
                    if ida_ua.decode_insn(insn, head) and not ida_idp.is_call_insn(insn):
                        for xref in idautils.CodeRefsFrom(head, 1):
                            if xref >= end_ea:
                                branch_targets.add(xref)
                for target in sorted(branch_targets):
                    if end_ea <= target <= end_ea + 32 and target not in managed_eas:
                        next_func = ida_funcs.get_func(target)
                        if next_func and next_func.start_ea not in managed_eas and (next_func.end_ea - next_func.start_ea) <= 64:
                            end_ea = max(end_ea, next_func.end_ea)
                            changed = True
                            break
                        elif not next_func:
                            cur = target
                            while cur < target + 64 and cur not in managed_eas and ida_bytes.get_byte(cur) != 0xCC:
                                insn = ida_ua.insn_t()
                                size = ida_ua.decode_insn(insn, cur)
                                if size <= 0:
                                    break
                                cur += size
                                if ida_idp.is_ret_insn(insn):
                                    break
                            if cur > end_ea:
                                end_ea = cur
                                changed = True
                                break

        key = hex(f_ea)
        functions[key] = hex(end_ea)

        if func.flags & ida_funcs.FUNC_NORET:
            noreturn.append(key)

        name = idc.get_name(f_ea)
        if name and "$$" not in name and not name.startswith(
            ("sub_", "nullsub_", "unknown_libname_", "def_", "jpt_", "loc_")
        ):
            symbols[key] = name

        if f_ea in icall_caller_funcs and name.startswith("sub_") and (func.end_ea - f_ea) <= 120:
            items = list(idautils.FuncItems(f_ea))
            if len(items) <= 26:
                disassembly = [idc.GetDisasm(item) for item in items]
                strings = set()
                for item in items:
                    for dref in idautils.DataRefsFrom(item):
                        raw = idc.get_strlit_contents(dref, -1, idc.STRTYPE_C)
                        if raw:
                            strings.add(raw.decode("utf-8", "ignore"))
                if len(strings) == 1 and any(
                    text.startswith(("jmp     rax", "call    rax")) for text in disassembly
                ):
                    icall_thunks[key] = next(iter(strings))

        for item in idautils.FuncItems(f_ea):
            switch_info = ida_nalt.get_switch_info(item)
            if not switch_info:
                continue
            cases = idaapi.calc_switch_cases(item, switch_info)
            if not cases:
                continue
            reg_name = idaapi.get_reg_name(switch_info.regnum, ptr_size) if switch_info.regnum >= 0 else None
            case_list = []
            for case_values, target in zip(cases.cases, cases.targets):
                if target == switch_info.defjump:
                    continue
                case_list.append({"values": [int(value) for value in case_values], "target": hex(target)})
            switches[hex(item)] = {
                "start": hex(switch_info.startea),
                "default": hex(switch_info.defjump) if switch_info.defjump != idc.BADADDR else None,
                "reg": reg_name,
                "cases": case_list,
            }

    payload = {
        "functions": functions,
        "noreturn": noreturn,
        "switches": switches,
        "icallThunks": icall_thunks,
        "symbols": symbols,
    }
    with open(out_path, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, separators=(",", ":"))

    return {key: len(payload[key]) for key in payload}


def _ida_output_path(idc) -> Path:
    if len(idc.ARGV) > 1:
        return Path(idc.ARGV[1]).expanduser().resolve()

    from_env = os.environ.get("CPP2IL_IDA_HINTS_OUT")
    if from_env:
        return Path(from_env).expanduser().resolve()

    idb_path = idc.get_idb_path()
    directory = Path(idb_path).parent if idb_path else Path.cwd()
    return (directory / "ida-hints.json").resolve()


def run_in_ida() -> int:
    """Direct IDAPython entry point."""
    import ida_auto
    import ida_kernwin
    import idc

    if hasattr(ida_auto, "auto_wait"):
        ida_auto.auto_wait()

    out_path = _ida_output_path(idc)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    counts = export_hints(out_path)

    print(f"Wrote {out_path}")
    for key in SUMMARY_KEYS:
        print(f"{key}: {counts[key]}")

    in_batch = os.environ.get("CPP2IL_IDA_EXIT") == "1" or bool(getattr(ida_kernwin.cvar, "batch", 0))
    if in_batch:
        idc.qexit(0)
    return 0


class McpClient:
    """Minimal JSON-RPC transport for an ``ida-mcp`` HTTP/SSE endpoint."""

    def __init__(self, url: str) -> None:
        self.url = url
        self.session_id: str | None = None
        self._next_id = 1

    def _post(self, payload: dict, timeout: float = 60.0) -> dict | None:
        headers = {
            "Content-Type": "application/json",
            "Accept": "application/json, text/event-stream",
        }
        if self.session_id:
            headers["Mcp-Session-Id"] = self.session_id

        request = urllib.request.Request(
            self.url,
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST",
        )
        try:
            with urllib.request.urlopen(request, timeout=timeout) as response:
                session_id = response.headers.get("Mcp-Session-Id")
                if session_id:
                    self.session_id = session_id
                raw = response.read().decode("utf-8")
                content_type = response.headers.get("Content-Type", "")
        except urllib.error.HTTPError as error:
            body = error.read().decode("utf-8", errors="replace")
            raise RuntimeError(f"MCP HTTP {error.code}: {body}") from error

        if not raw.strip():
            return None

        if "text/event-stream" in content_type:
            last_message = None
            for line in raw.splitlines():
                if line.startswith("data:"):
                    chunk = line[5:].strip()
                    if chunk:
                        last_message = json.loads(chunk)
            if last_message is None:
                raise RuntimeError(f"Empty SSE response from MCP: {raw[:400]}")
            return last_message

        return json.loads(raw)

    def initialize(self) -> None:
        response = self._post(
            {
                "jsonrpc": "2.0",
                "id": self._next_id,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2025-03-26",
                    "capabilities": {},
                    "clientInfo": MCP_CLIENT_INFO,
                },
            }
        )
        self._next_id += 1
        if not response or "error" in response:
            raise RuntimeError(f"MCP initialize failed: {response}")
        self._post({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}})

    def call_tool(self, name: str, arguments: dict, timeout: float = 600.0) -> dict:
        request_id = self._next_id
        self._next_id += 1
        response = self._post(
            {
                "jsonrpc": "2.0",
                "id": request_id,
                "method": "tools/call",
                "params": {"name": name, "arguments": arguments},
            },
            timeout=timeout,
        )
        if not response:
            raise RuntimeError(f"Empty response from tool {name}")
        if "error" in response:
            raise RuntimeError(f"MCP error in {name}: {response['error']}")
        result = response["result"]
        if result.get("isError"):
            raise RuntimeError(f"Tool {name} returned error: {result}")
        if result.get("structuredContent") is not None:
            return result["structuredContent"]
        for item in result.get("content", []):
            if item.get("type") == "text":
                text = item.get("text", "")
                try:
                    return json.loads(text)
                except json.JSONDecodeError:
                    return {"text": text}
        return result


def _export_script(out_path: Path) -> str:
    """Return remote-side code that runs the shared extraction routine."""
    source = textwrap.dedent(inspect.getsource(export_hints))
    return f"{source}\nexport_hints({str(out_path)!r})\n"


def _work_database(idb: Path, out_dir: Path) -> Path:
    """Copy ``idb`` to a disposable sibling database and return the copy."""
    work = out_dir / f".ida-export-work-{os.getpid()}{idb.suffix}"
    for sidecar in out_dir.glob(f".ida-export-work-{os.getpid()}.*"):
        sidecar.unlink(missing_ok=True)
    shutil.copy2(idb, work)
    return work


def run_via_mcp(args: argparse.Namespace) -> int:
    idb = args.idb.resolve() if args.idb is not None else None
    out_path = args.out.expanduser().resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)

    client = McpClient(args.mcp_url)
    client.initialize()

    instance_id = args.instance_id
    opened_here = False
    work: Path | None = None
    try:
        if instance_id is None:
            if idb is None:
                raise RuntimeError("--idb is required to open a database")
            open_path = idb
            if not args.in_place:
                work = _work_database(idb, out_path.parent)
                open_path = work
            opened = client.call_tool(
                "open_database", {"path": str(open_path), "set_current": False}, timeout=300.0
            )
            instance_id = opened["instance_id"]
            opened_here = True

        result = client.call_tool(
            "execute_python",
            {"instance_id": instance_id, "code": _export_script(out_path), "timeout": 300},
            timeout=360.0,
        )
        stderr = result.get("stderr") or ""
        if stderr.strip():
            print(stderr.rstrip(), file=sys.stderr)
        print(json.dumps(result.get("result"), indent=2))
    finally:
        if opened_here:
            client.call_tool("close_database", {"instance_id": instance_id}, timeout=120.0)
        if work is not None:
            for sidecar in work.parent.glob(f".ida-export-work-{os.getpid()}.*"):
                sidecar.unlink(missing_ok=True)
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Export ida-hints.json from IDA Pro, directly or through ida-mcp.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument(
        "--idb",
        type=Path,
        help="Path to the .i64/.idb database (or the binary to analyze). Required unless --instance-id is used.",
    )
    parser.add_argument("--out", type=Path, default=Path("ida-hints.json"), help="Output JSON file path.")
    parser.add_argument(
        "--mcp-url",
        default=os.environ.get("IDA_MCP_URL", DEFAULT_MCP_URL),
        help="IDA MCP JSON-RPC HTTP/SSE endpoint.",
    )
    parser.add_argument(
        "--in-place",
        action="store_true",
        help="Open --idb directly instead of exporting from a disposable copy of the database.",
    )
    parser.add_argument(
        "--instance-id",
        help="Use an already-open database session instead of opening and closing one.",
    )
    args = parser.parse_args(argv)

    if args.idb is None and args.instance_id is None:
        parser.error("--idb is required unless --instance-id is provided")
    if args.idb is not None and not args.idb.is_file():
        parser.error(f"--idb does not point at a file: {args.idb}")
    return args


def main(argv: list[str] | None = None) -> int:
    if _IN_IDA:
        return run_in_ida()
    return run_via_mcp(parse_args(argv))


if __name__ == "__main__":
    sys.exit(main())
elif _IN_IDA:  # IDA may execute the file without setting __name__ to "__main__".
    main()
