"""Tiny synthetic storage checks. The full restore is a separate CLI step."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import archive
import diagnostic as d
import probes
import syntax


def records(*rows):
    return b"".join(archive.RECORD.pack(*row) for row in rows)


class ArchiveTests(unittest.TestCase):
    @unittest.skipUnless(archive.ARCHIVE.is_file(), "D1 archive absent")
    def test_release_digest(self):
        self.assertEqual(d.digest(archive.ARCHIVE),
                         "d5945173c3f68a3c03366221a8fbf400b24bbd7a97fb9436afdf76758101cb0c")

    def test_round_trip(self):
        # Six fitting survivors. The frozen shuffle maps them to 3,4,2,1,5,6.
        claim = ("P", 0, -1, "width", "=", "vA1x", "vA1y")
        proposals = [(10, claim)] * 11
        payload = records(*([(0, 256, 0)] * 6), (4, 7, 2), (5, 0, 1),
                          (6, 0, 0), (7, 0, 0), (8, 0, 0),
                          (1, 2560, 2559), (4, 2560, 123), (4, 4, 0),
                          (2, 2560, 19), (3, 2560, 34), (0, 2560, 0))
        with tempfile.TemporaryDirectory() as td, \
                patch.object(syntax, "generate", return_value=proposals), \
                patch.object(probes.Pool, "screen", side_effect=AssertionError):
            path = Path(td)
            archive.decode(payload, path)
            fit = list(d.lines(path / "fit.jsonl.gz"))
            challenge = list(d.lines(path / "challenge.jsonl.gz"))
            self.assertEqual(fit[0], [1, 10, list(claim)])
            self.assertEqual(fit[13][2]["unevaluated"], 249)
            self.assertEqual(fit[15], [8, "alias", 1])
            self.assertEqual(fit[17::2], [[9, "discard", "no_positive_tick"],
                                         [10, "discard", "missing_variable"],
                                         [11, "discard", "missing_table"]])
            self.assertEqual([i for i, _, _ in challenge], [3, 4, 2, 1, 5, 6])
            rows = probes.Pool([], d.SEEDS["probes"]).rows("P", "width", "challenge")
            self.assertEqual(challenge[0][2]["witness"], list(rows[-1]))
            self.assertTrue(challenge[1][2]["complete"])
            self.assertIsNone(challenge[-1][2]["replayed"])
            self.assertEqual(archive.encode(path), payload)
            with self.assertRaisesRegex(ValueError, "checksum mismatch"):
                archive.verify(path)
            with self.assertRaises(FileExistsError):
                archive.restore(path)

    def test_bad_records(self):
        proposals = [(5, ("S", 0, -1, "-", "=", "0", "0"))]
        for payload in (b"", records((4, 7, 7)), records((0, 10, 0)),
                        records((6, 0, 0), (6, 0, 0))):
            with self.subTest(data=payload), tempfile.TemporaryDirectory() as td, \
                    patch.object(syntax, "generate", return_value=proposals):
                with self.assertRaises(ValueError):
                    archive.decode(payload, Path(td))


if __name__ == "__main__":
    unittest.main()
