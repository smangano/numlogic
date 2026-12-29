"""Synthetic, sealed D1 journals only. No private data or experiment outputs."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import blind
import diagnostic as d


HALF = [[0, 0], [0, 1]] * 3
ZERO = [[0, 0]] * 6


def synthetic(root, verdict="refuted"):
    run = root / "private"
    run.mkdir()
    d.dump(root / "tables.json", [HALF, ZERO])
    d.dump(root / "manifest.json", dict(
        files={"tables.json": d.digest(root / "tables.json")}, seeds=d.SEEDS))
    journals = {p: d.Journal(run / (p + ".jsonl.gz")) for p in ("fit", "challenge", "check")}

    def screen(failures=0, complete=True):
        return dict(failures=failures, complete=complete, replayed=bool(failures),
                    witness="SECRET")

    for i in range(1, 13):
        terms = {1: ["0", "1"], 2: ["1", "0"]}.get(i, ["vA1x", f"wA{(i-3)%6}x"])
        claim = ["S", 1, -1, "-" if i <= 8 else "odd", "=", *terms]
        journals["fit"].write(i, 11, claim)
        if i == 1:
            journals["fit"].write(i, "discard", "SECRET")
        elif i == 2:
            journals["fit"].write(i, "alias", 1)
        else:
            journals["fit"].write(i, "fit", {3: screen(2), 4: screen(3, False),
                                              5: screen(0, False)}.get(i, screen()))
    for i in range(12, 6, -1):  # 6 never got a challenge
        journals["challenge"].write(i, "challenge", {
            7: screen(4, False), 8: screen(1, False)}.get(i, screen()))
    for i in (12, 10, 9):  # 11 unknown, 10 applicable but never dispatched
        journals["check"].write(i, "scope", "unsupported" if i == 9 else "available")
    journals["check"].write(12, verdict, "SECRET")
    journals["check"].write(12, "contrast", "SECRET", screen(4))
    phases = [dict(phase=name, sha256=j.close()) for name, j in journals.items()]
    d.dump(run / "summary.json", dict(phases=phases, overall=dict(raw=12, distinct=11),
                                      manifest=d.digest(root / "manifest.json")))
    d.dump(run / "receipt.json", dict(valid=True, summary=d.digest(run / "summary.json")))
    return run


class BlindTests(unittest.TestCase):
    def test_sampling(self):
        for near, four, expected in [(3, 20, (3, 7)), (14, 1, (9, 1)),
                                      (0, 0, (0, 0)), (8, 8, (5, 5)), (1, 3, (1, 3))]:
            statuses = ["near"]*near + ["four"]*four + [
                "discard", "available", "unsupported", "partial"]*30
            items = [(i, [], s) for i, s in enumerate(statuses)]
            key = blind.sample(items)
            self.assertEqual(key, blind.sample(items))
            groups = key["groups"]
            self.assertEqual(groups["2"], dict(size=near+four, drawn=sum(expected)))
            self.assertEqual((groups["2-near"]["drawn"], groups["2-four"]["drawn"]), expected)
            self.assertEqual(key["shortfall_before_backfill"],
                             {"2-near": max(0, 5-near), "2-four": max(0, 5-four)})
            self.assertEqual(len({e["id"] for e in key["entries"]}),
                             len(key["entries"]))
            self.assertEqual(len(key["entries"]), 40+sum(expected))
            self.assertEqual(Counter(e["group"] for e in key["entries"]),
                             Counter({g: v["drawn"] for g, v in groups.items() if g != "2"}))

    def test_packet(self):
        packets = []
        for verdict in ("universal", "refuted"):
            with TemporaryDirectory() as td:
                root = Path(td)
                run = synthetic(root, verdict)
                output = root / "sample.md"
                key = run / "blind-key.json"
                blind.publish(run, output, here=root)
                data = json.loads(key.read_bytes())
                self.assertEqual(key.stat().st_mode & 0o077, 0)
                self.assertEqual(data["packet"], d.digest(output))
                self.assertEqual({e["id"]: e["status"] for e in data["entries"]}, {
                    1: "discard", 3: "near", 4: "partial_failure", 5: "partial",
                    6: "no_challenge", 7: "four", 8: "partial_failure", 9: "unsupported",
                    10: "available", 11: "unknown", 12: "available"})
                self.assertEqual(data["groups"]["5"], dict(size=5, drawn=5))
                packet = output.read_text()
                self.assertIn("M₁", packet)
                self.assertNotIn("M₂", packet)
                for token in ("SECRET", "cost", "alias", "ledger", "fit", "proof",
                              "challenge", "unsupported", "group", "failure", verdict):
                    self.assertNotIn(token, packet)
                packets.append(packet)
                with self.assertRaises(FileExistsError):
                    blind.publish(run, root / "new.md", here=root)
                self.assertFalse((root / "new.md").exists())
        self.assertEqual(*packets)

    def test_checksums_and_exclusive_paths(self):
        for name in ("manifest.json", "tables.json", "private/summary.json",
                     "private/fit.jsonl.gz", "private/challenge.jsonl.gz", "private/check.jsonl.gz"):
            with self.subTest(name=name), TemporaryDirectory() as td:
                root = Path(td)
                run = synthetic(root)
                out = root / "sample.md"
                out.write_text("existing")
                with self.assertRaises(FileExistsError):
                    blind.publish(run, out, here=root)
                self.assertEqual(out.read_text(), "existing")
                with (root / name).open("ab") as f:
                    f.write(b" ")
                with self.assertRaisesRegex(ValueError, "checksum"):
                    blind.publish(run, root / "other.md", here=root)
                self.assertFalse((root / "other.md").exists())
                self.assertFalse((run / "blind-key.json").exists())

    def test_scope_and_notation(self):
        names = {0: "M₂", 1: "M₁"}
        self.assertEqual(blind.statement(("T", 0, 1, "wide", "<=", "+wB6x", "hA2x"), names),
                         "M₂, M₁ · For every integer x ≥ 4, "
                         "`width(M₁⁶(x)) + 1 ≤ high(M₂²(x))`.")
        self.assertEqual(blind.statement(("P", 1, -1, "tail", "<", "pA0x", "lA1y"), names),
                         "M₁ · For all integers x, y ≥ 0 with ⌊x/2⌋ = ⌊y/2⌋, "
                         "`ones(x) < low(M₁¹(y))`.")


if __name__ == "__main__":
    unittest.main()
