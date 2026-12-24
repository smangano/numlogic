"""Regression tests for the incomplete teacher and the recorded feedback."""
import json
import unittest

from CheckInductiveCountdown import DATA
from CountdownTeacher import Reader, Teacher, encode
from SmallMachineArithmetic import dec, step


class CountdownTests(unittest.TestCase):
    def test_pipeline_against_direct_ticks(self):
        for code in (14252, 9450):
            teacher = Teacher(code)
            table = dec(code, 3)
            for x in range(1024):
                z = step(table, 3, x)
                self.assertEqual(teacher.tick(x), z)
                expected = step(table, 3, step(table, 3, z)) != z
                state = ((0,), ())
                for b in encode(0, x)[1:]:
                    state = teacher.pipe(state, int(b))
                self.assertEqual(teacher.fails_on_zeros(state), expected, (code, x))

    def test_padding_and_width_change(self):
        teacher = Teacher(9450)
        self.assertEqual(teacher.query("10#01"), (None, "0#1101"))
        self.assertEqual(teacher.query("0#1101")[0], None)
        self.assertEqual(teacher.query("#"), (True, None))
        self.assertEqual(teacher.query("0#0"), (False, None))
        self.assertEqual(teacher.query("##"), (False, None))
        # A scanner emitting only zeros loses all high bits, but must
        # retain the mandatory padding before the new marker.
        self.assertEqual(Teacher(0).query("111#11"), (None, "00#"))

    def test_counterexamples(self):
        for record in json.loads(DATA.read_text()):
            teacher = Teacher(record["code"])
            for e in record["trace"]:
                if "counterexample" not in e:
                    continue
                reader = Reader(**e["rejected"])
                example = e["counterexample"]
                self.assertEqual(teacher.validate(reader), tuple(example))
                if len(example) == 2:
                    src, dst = example
                    self.assertTrue(reader.run(src))
                    self.assertFalse(reader.run(dst))
                    self.assertEqual(teacher.query(src)[1], dst)
                else:
                    label = teacher.query(example[0])[0]
                    self.assertIsNotNone(label)
                    self.assertNotEqual(reader.run(example[0]), label)
            self.assertIsNone(teacher.validate(Reader(**record["dfa"])))


if __name__ == "__main__":
    unittest.main()
