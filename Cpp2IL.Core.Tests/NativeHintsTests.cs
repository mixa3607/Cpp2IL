using System.IO;
using System.Text.Json;

namespace Cpp2IL.Core.Tests;

public class NativeHintsTests
{
    [Test]
    public void ParsesValidNativeHintsV2()
    {
        var hints = NativeHints.Parse("""
        {
          "schemaVersion": 2,
          "functions": { "0x180001000": "0x180001080" },
          "noreturn": ["0x180002000"],
          "switches": {
            "0x180003020": {
              "start": "0x180003000",
              "default": "0x180003090",
              "reg": "rax",
              "cases": [
                { "values": [1, 3], "target": "0x180003040" }
              ]
            }
          },
          "icallThunks": { "0x180004000": "UnityEngine.Time::get_time()" },
          "symbols": { "0x180005000": "powf", "0x180005100": "memmove" },
          "eh": {
            "0x180006000": {
              "format": "fh4",
              "isFinallyOnly": true,
              "isNoOpFinally": true,
              "catchCount": 0,
              "tryRanges": [["0x180006010", "0x180006040"]],
              "continuations": ["0x180006050"],
              "funclets": [
                { "va": "0x180009000", "endVa": "0x180009030", "isCatchAll": true, "continuations": ["0x180006050"] }
              ]
            }
          },
          "outlinedHelpers": {
            "0x180007000": { "kind": "gcBarrierIdentity" },
            "0x180007100": {
              "kind": "gcBarrierStores",
              "stores": [{ "offset": 0, "size": 8, "argIndex": 1, "isRef": true }]
            },
            "0x180007200": {
              "kind": "interfaceInvoker",
              "interfaceTypeVa": "0x182d5ba40",
              "slot": 2,
              "hiddenRet": false,
              "thisArgIndex": 2
            }
          },
          "globals": { "gcIncrementalFlag": "0x182eb5d50" }
        }
        """);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(hints.SchemaVersion, Is.EqualTo(2));
            Assert.That(hints.Functions[0x180001000UL], Is.EqualTo(0x180001080UL));
            Assert.That(hints.Noreturn.Contains(0x180002000UL), Is.True);
            Assert.That(hints.Switches[0x180003020UL].Reg, Is.EqualTo("rax"));
            Assert.That(hints.IcallThunks[0x180004000UL], Is.EqualTo("UnityEngine.Time::get_time()"));
            Assert.That(hints.Symbols[0x180005000UL], Is.EqualTo("powf"));
            Assert.That(hints.Eh[0x180006000UL].IsFinallyOnly, Is.True);
            Assert.That(hints.Eh[0x180006000UL].IsNoOpFinally, Is.True);
            Assert.That(hints.Eh[0x180006000UL].Continuations, Is.EqualTo(new[] { 0x180006050UL }));
            Assert.That(hints.OutlinedHelpers[0x180007000UL].Kind, Is.EqualTo("gcBarrierIdentity"));
            Assert.That(hints.OutlinedHelpers[0x180007100UL].Stores.Count, Is.EqualTo(1));
            Assert.That(hints.OutlinedHelpers[0x180007200UL].InterfaceTypeVa, Is.EqualTo(0x182d5ba40UL));
            Assert.That(hints.OutlinedHelpers[0x180007200UL].Slot, Is.EqualTo(2));
            Assert.That(hints.Globals["gcIncrementalFlag"], Is.EqualTo(0x182eb5d50UL));
        }
    }

    [Test]
    public void RejectsConflictingDuplicatesAndMalformedJson()
    {
        Assert.Throws<InvalidDataException>(() => NativeHints.Parse("""
        {
          "functions": {
            "0x180001000": "0x180001040",
            "0x0180001000": "0x180001080"
          }
        }
        """));

        Assert.Throws<InvalidDataException>(() => NativeHints.Parse("""
        {
          "switches": {
            "0x180003020": {
              "start": "0x180003000",
              "default": null,
              "reg": "rax",
              "cases": [
                { "values": [2], "target": "0x180003040" },
                { "values": [2], "target": "0x180003050" }
              ]
            }
          }
        }
        """));

        Assert.Catch<JsonException>(() => NativeHints.Parse("{ not valid json"));
    }
}
