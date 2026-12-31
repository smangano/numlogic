"""D2.22d exact evidence and separation of controls."""
from copy import deepcopy
from itertools import permutations, product
from unittest import TestCase
from unittest.mock import patch

from oel import d222d as lab, d222d_lean, d222dfind as find, d222dgraph, d222tasks, scanner


class Readers(TestCase):
    def test_exhaustive_relabelling(self):
        # Independent census over all labelled tables. Minimize after
        # dropping unreachable states, up to all permutations fixing zero.
        def normal(d):
            k = len(d)//2
            return min(tuple(p[d[2*p.index(i)+b]] for i in range(k) for b in (0, 1))
                       for suffix in permutations(range(1, k)) for p in [(0,)+suffix])

        expected = set()
        for n in range(1, 4):
            for d in product(range(n), repeat=2*n):
                reach = {0}
                for _ in range(n):
                    reach |= {d[2*q+b] for q in reach for b in (0, 1)}
                if len(reach) == n:
                    expected.add(normal(d))
        got = list(lab.readers())
        self.assertEqual(len(got), 229)
        self.assertEqual(expected, {normal(d) for d in got})
        self.assertEqual(len(expected), len(got))

    def test_empty_and_final_fee(self):
        d = (1, 0, 0, 1)
        self.assertEqual(lab.tally(d, 0), (0, 0, 0, 0, 0))
        self.assertEqual(lab.tally(d, 6), (1, 0, 0, 2, 1))
        r = dict(next=d, candidate=dict(pay=[5, 4, 3, 2], end=[9, 7]))
        self.assertEqual(lab.price(r, 0), 9)
        self.assertEqual(lab.price(r, 6), 16)

    def test_average_dominance(self):
        # 110 (one zero, two ones) has shorter width than either endpoint.
        # Neither 1000 nor 1111 alone gives the same test as the mixture.
        words = [(6,)*8+(8,), (6,)*8+(15,)]
        links = [[[(0, 1), (1, 1)]]*8]*2
        lab.verify_cover([0, 0], words, links)
        for broken in ([], [[[(0, 1)]]*8]*2, [[[(1, 1)]]*8]*2, [[[(2, 1)]]*8]*2,
                       [[[(-1, 1)]]*8]*2, [[[(0, 0)]]*8]*2):
            with self.assertRaises(ValueError):
                lab.verify_cover([0, 0], words, broken)
        with self.assertRaises(ValueError):
            lab.verify_cover([0, 0], [(2,)*9], [[[(0, 1)]]*8])
        with self.assertRaises(ValueError):
            lab.verify_cover([1, 1, 0, 0], [(0,)*8+(1,)], [[[(0, 1)]]*8])

    def test_shift_exposes_rebound(self):
        w = [(31,)+(1,)*8+(3,)]
        self.assertFalse(list(find.violation(w, (0, 0), (1, 1), [0])))
        self.assertEqual(next(find.violation(w, (0, 0), (1, 1), [0], True))[:2], (1, 8))

    def test_product_closure_refutation_and_limit(self):
        half = scanner.table([[0, 0], [0, 1]]*3)
        args = ((0, 0), (1, 1), (0,))
        self.assertEqual(d222dgraph.prefix_test(half, *args, m=2)[0], 'closed')
        self.assertEqual(d222dgraph.prefix_test(half, *args, m=2, limit=1)[0], 'label limit')
        self.assertEqual(d222dgraph.prefix_test(scanner.table([[0, 0]]*6), *args)[0],
                         'needs trimming')
        t = scanner.table(lab.tasks()[13820])
        result, _, (x, m, v) = d222dgraph.prefix_test(t, *args)
        self.assertEqual((result, m), ('failure', 8))
        self.assertEqual(list(v), scanner.orbit(t, x, m))
        self.assertGreater(v[-1].bit_length(), max(v[:-1]).bit_length())

    def test_record_generation(self):
        for code, rows in lab.tasks().items():
            t = scanner.table(rows)
            seeds = list(find.structured(t, find.starts(code), 12))
            self.assertEqual(len(set(seeds)), 12)
            for x in seeds:
                v = scanner.orbit(t, x, 8)
                self.assertGreater(v[-1].bit_length(), max(v[:-1]).bit_length())


class Archive(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = lab.check()

    def test_boundary(self):
        with patch.object(d222tasks, 'catalog', side_effect=AssertionError('source lookup')):
            self.assertEqual(tuple(lab.tasks()), (5022, 13814, 13820, 28935, 40338, 40554))
        opens = [(c['code'], j) for c in self.report['cases'] for j, r in enumerate(c['readers'])
                 if r['status'] == 'open']
        self.assertEqual(opens, [(13820, j) for j in (106, 115, 142)])
        root = lab.HERE.parents[2]
        self.assertIn(f'reportSHA="{lab.PIN}"', (root/'wolfram/D222dWindows.wl').read_text())
        for name, source, _ in d222d_lean.sources(self.report):
            self.assertEqual(source, (lab.HERE/(name+'.lean')).read_text())

    def test_cover_needs_all_links(self):
        c = self.report['cases'][1]
        r = c['readers'][5]
        t = scanner.table(c['rows'])
        words = [lab.trace(t, pair) for pair in r['samples']]
        links = deepcopy(r['links'])
        self.assertEqual(find.cover(tuple(r['next']), list(enumerate(words)))[0][0], 0)
        links[0][0] = []
        with self.assertRaises(ValueError):
            lab.verify_cover(r['next'], words, links)

    def test_worked_example(self):
        c = self.report['cases'][2]
        r = c['readers'][106]
        t = scanner.table(c['rows'])
        self.assertEqual([lab.price(r, x) for x in scanner.orbit(t, 3, 8)],
                         [14, 26, 80, 56, 74, 80, 80, 21, 50])
        self.assertEqual([lab.price(r, x) for x in scanner.orbit(t, 4, 8)],
                         [62, 44, 38, 51, 15, 14, 26, 80, 56])
        with self.assertRaises(ValueError):
            lab.check_fit(r, [(0,)*8+(1 << 40,)])
