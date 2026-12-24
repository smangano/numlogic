"""Checks for multi-period teachers and their independent finite products."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import unittest

from CheckOpenCountdown import Residual, TARGETS, check
from CountdownTeacher import encode
from OpenCountdownTeacher import GOALS, PeriodTeacher
from ReplayOpenCountdown import Replay, minimal_size, replay
from SmallMachineArithmetic import zero_tail

ROOT = Path(__file__).resolve().parents[1]


class Trials(unittest.TestCase):
    def test_streams_and_residuals(self):
        self.assertEqual(GOALS, TARGETS)
        for code, (c, ds) in GOALS.items():
            teacher = PeriodTeacher(code)
            direct = Replay(code)
            residual = Residual(direct.table, zero_tail(direct.table), c, ds)
            examples = list(range(2048))
            for n in (23, 64, 107, 400):
                examples.extend([1 << n, (1 << n)-1, (1 << n) + 0x1A64])
            for x in examples:
                stream, rem = teacher.start(), residual.start
                for bit in encode(0, x)[1:]:
                    stream = teacher.pipe(stream, int(bit))
                    rem = residual.extend(rem, int(bit))
                expected = direct.timely(0, x)
                self.assertEqual(not teacher.fails_on_zeros(stream), expected, (code, x))
                self.assertEqual(residual.returns(rem), expected, (code, x))
                self.assertEqual(teacher.returns(x), expected, (code, x))

    def test_control_and_faults(self):
        for r in json.loads((ROOT / "results" / "inductive-countdown.json").read_text()):
            check(r["code"], r["dfa"])
            for e in r["trace"]:
                if "rejected" in e:
                    with self.assertRaises(RuntimeError):
                        check(r["code"], e["rejected"])

    def test_replay(self):
        with redirect_stdout(StringIO()):
            for code in GOALS:
                path = ROOT / "results" / f"learning-{code}.jsonl"
                events = [json.loads(line) for line in path.read_text().splitlines()]
                self.assertEqual(events[0]["code"], code)
                replay(events)
                with self.assertRaises(RuntimeError):
                    replay(events[:-1])
                bad = next(e for e in events if e["event"] == "correct")
                bad["example"] = ["#"]
                with self.assertRaises(RuntimeError):
                    replay(events)

    def test_minimized_counts(self):
        self.assertEqual(minimal_size({"rows": [[1, 0, 0], [0, 1, 1]], "accept": []}), 1)
        self.assertEqual(minimal_size({"rows": [[1, 0, 0], [0, 1, 1]], "accept": [0]}), 2)

    def test_changing_width(self):
        for code in (13815, 40374):
            teacher = PeriodTeacher(code)
            direct = Replay(code)
            grew = shrank = False
            for i in range(1, 9):
                for x in range(256):
                    y = direct.tick(x)
                    label, word = teacher.query(encode(i, x))
                    self.assertEqual(word, encode(i-1, y))
                    self.assertEqual(label is False, not direct.timely(i, x))
                    grew |= y.bit_length() > x.bit_length()
                    shrank |= y.bit_length() < x.bit_length()
            self.assertTrue(grew and shrank, code)


if __name__ == "__main__":
    unittest.main()
