using System.IO;
using System.Text.Json;

namespace Cpp2IL.Core.Tests;

public class IdaHintsTests
{
    [Test]
    public void ParsesValidIdaHints()
    {
        var hints = IdaHints.Parse("""
        {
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
          "symbols": { "0x180005000": "powf" }
        }
        """);

        using (Assert.EnterMultipleScope())
        {
            Assert.That(hints.Functions[0x180001000UL], Is.EqualTo(0x180001080UL));
            Assert.That(hints.Noreturn.Contains(0x180002000UL), Is.True);
            Assert.That(hints.Switches[0x180003020UL].Reg, Is.EqualTo("rax"));
            Assert.That(hints.IcallThunks[0x180004000UL], Is.EqualTo("UnityEngine.Time::get_time()"));
            Assert.That(hints.Symbols[0x180005000UL], Is.EqualTo("powf"));
        }
    }

    [Test]
    public void RejectsConflictingDuplicatesAndMalformedJson()
    {
        Assert.Throws<InvalidDataException>(() => IdaHints.Parse("""
        {
          "functions": {
            "0x180001000": "0x180001040",
            "0x0180001000": "0x180001080"
          }
        }
        """));

        Assert.Throws<InvalidDataException>(() => IdaHints.Parse("""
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

        Assert.Catch<JsonException>(() => IdaHints.Parse("{ not valid json"));
    }
}
