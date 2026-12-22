"""Known 13820 controls and negative cases for the preliminary screen."""
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from oel import scanner
import replay_translations as audit
import screen_translations as screen
import summarize_translations as report


ROWS = scanner.table([list(divmod(13820 // 6**i % 6, 2)) for i in range(6)])


class TranslationTests(unittest.TestCase):
    def test_stored_records_and_accounting(self):
        base = Path(__file__).resolve().parents[1] / 'examples' / 'm15'
        examples = (base / 'examples.jsonl').read_text().splitlines()
        self.assertEqual(len(examples), 12)
        self.assertEqual(sum(audit.replay(json.loads(e)) for e in examples), 524)
        summary = json.loads((base / 'summary.json').read_text())
        self.assertEqual(summary['status'], 'sample-only')
        self.assertEqual([r['code'] for r in summary['results']], [screen.CONTROL, *screen.FAST])
        for r in summary['results']:
            self.assertEqual(r['passed'], r['outside'] + r['additional'])
            self.assertEqual(r['passed'], sum(r[f'free{i}'] for i in range(2, 6)))
            self.assertEqual(r['comparisons'], sum(r[f'free{i}'] * (2**i + 3**i - 1)
                                                   for i in range(2, 6)))

    def test_product_checks_sets_not_counts(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / '13815.jsonl'
            two = screen.record(13815, (9,10), (4,4), 4, (-4,4))
            four = screen.record(13815, (9,10,9,11), (4,)*4, 4, (-4,4,-4,4))
            path.write_text(json.dumps(two) + '\n' + json.dumps(four) + '\n')
            meta = dict(code=13815, sha256=screen.fingerprint(path), patterns=[two, four],
                        counts=dict(free_2=1, free_4=1, fresh_passed=2,
                                    fresh_outside=1, fresh_extended=1))
            result = report.reduce_file(path.parent, meta, [])
            self.assertFalse(result['stride4Products'][0]['exactProduct'])
            path.write_text('')
            with self.assertRaises(ValueError):
                report.reduce_file(path.parent, meta, [])

    def test_grid_and_guard_counts(self):
        for m in screen.MODULI:
            choices = 8 if m == 2 else 2*m
            for width in screen.WIDTHS:
                expected = (choices+2)**width - 2**width - width*choices*2**(width-1)
                self.assertEqual(sum(1 for _ in screen.domains(width, m)), expected)
                steps = (m,)*width
                short = set(screen.offsets(steps, screen.FIT))
                long = set(screen.offsets(steps, screen.FRESH))
                self.assertEqual(len(short), 2**width - 1)
                self.assertEqual(len(long), 3**width - 1)
                self.assertFalse(short & long)
                self.assertIn((7*m,) + (0,)*(width-1), long)

    def test_controls_with_two_evaluators(self):
        for key in screen.CONTROLS:
            start, stride, t, shift = key
            alive = {t: shift}
            lookup = lambda point: screen.changes(ROWS, point)
            self.assertEqual(lookup(start)[t], shift)
            for grid in (screen.FIT, screen.FRESH):
                self.assertFalse(list(screen.eliminate(lookup, start, stride, alive, grid)))
            n = sum(s != 0 for s in stride)
            packet = json.loads(json.dumps(screen.record(13820, *key)))
            self.assertEqual(audit.replay(packet), 2**n + 3**n - 1)
            packet['delta'][-1] -= 1
            with self.assertRaises(ValueError):
                audit.replay(packet)

    def test_mixed_short_and_long_witness(self):
        start, stride = (2, 1, 1), (2, 0, 2)
        alive = {1: (-1, 0, 1), 3: (-1, 0, 1)}
        def lookup(point):
            values = {1: (-1, 0, 1), 3: (-1, 0, 1)}
            if point == (16, 1, 1):
                del values[3]  # At tick three the word has lost a run.
            return values
        self.assertFalse(list(screen.eliminate(lookup, start, stride, alive, screen.FIT)))
        missed = list(screen.eliminate(lookup, start, stride, alive, screen.FRESH))
        self.assertEqual(missed, [(3, (-1, 0, 1), (16, 1, 1))])
        self.assertEqual(alive, {1: (-1, 0, 1)})

    def test_fixed_and_moving_positions(self):
        self.assertEqual(screen.category((2,0,2), (-1,0,1)), 'outside')
        self.assertEqual(screen.category((2,0,2), (-1,1,1)), 'extended')
        self.assertEqual(screen.category((2,2,2), (-1,0,1)), 'extended')
        self.assertEqual(screen.category((2,2,0), (-1,2,0)), 'extended')

    def test_replay_rejects_bad_guards(self):
        original = json.loads(json.dumps(screen.record(13820, *next(iter(screen.CONTROLS)))))
        for invalid in (dict(ticks=0), dict(ticks=True), dict(stride=[2,0,3]),
                        dict(stride=[2,0,0]), dict(start=[0,1,1]), dict(start=None),
                        dict(delta=[0,0,0]), dict(code=6**6), dict(extra=2)):
            with self.assertRaises(ValueError):
                audit.replay(original | invalid)
        with self.assertRaises(ValueError):
            audit.unique_keys([('code',1),('code',2)])

    def test_known_merger_is_not_a_constant_shift(self):
        # Only a diagnostic of D_even_odd / D_even_even from SmallMachine13820Runs.
        for a,b,c in product((2,4), (1,3), (1,2,3,4)):
            seed = screen.word((a,1,b,1,c))
            merged = (a-1,1,b+1+c)
            expected = merged + (1,1) if c%2 else merged
            self.assertEqual(scanner.tick(ROWS, seed), audit.pack(expected))
        self.assertEqual(screen.changes(ROWS, (4,1,3,1,1))[1], (-1,0,2,0,0))
        self.assertEqual(screen.changes(ROWS, (4,1,3,1,3))[1], (-1,0,4,0,-2))
        self.assertNotIn(1, screen.changes(ROWS, (4,1,3,1,2)))
