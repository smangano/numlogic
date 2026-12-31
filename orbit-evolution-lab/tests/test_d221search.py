"""Independent checks of the D2.21 enumeration and its finite counterexamples."""

from itertools import product
import unittest
from unittest.mock import patch

from oel import d221, d221search as search


def enumerate_readers(padded):
    """Use partial transitions, the actual two W words and path counts."""
    defined = 0
    fits = []
    for n in (1, 2):
        states = range(n)
        transitions = [None, *product(states, (0, 1))]
        for table in product(transitions, repeat=2*n):
            def consume(q, digits):
                cost = 0
                for b in digits:
                    edge = table[2*q+b]
                    if edge is None:
                        return None
                    q, fee = edge
                    cost += fee
                return q, cost

            # With at most two states, only self-loops and swaps can
            # prevent a reader from halting on a stream of zeros.
            zeros = [e[0] if e else None for e in table[::2]]
            if padded and (any(zeros[q] == q for q in states) or zeros == [1, 0]):
                continue
            defined += n*n
            for i, j in product(states, repeat=2):
                # Residue 1 becomes 2, with 011 above it. Residue 2
                # becomes 1, with 101 above it. Read from the right.
                first = consume(j, (1, 1, 0))
                second = consume(i, (1, 0, 1))
                if not first or first[0] != i or not first[1] or second != (j, first[1]):
                    continue
                # With no upper digits, the finite 011 is written 11.
                if not padded and consume(j, (1, 1))[1] != first[1]:
                    continue
                counts = [1]*n
                for _ in range(8):
                    counts = [sum(counts[e[0]] for e in table[2*q:2*q+2] if e)
                              for q in states]
                edges = [-1 if e is None else 2*e[0]+e[1] for e in table]
                fits.append((counts[i]+counts[j], -first[1], n, [i, j], edges))
    return defined, [dict(live=s, gain=-g, start=start, edges=edges)
                     for s, g, _, start, edges in sorted(fits)]


def tick(x):
    # Decode the six rows directly from the number in base 6.
    state = raw = 0
    for j in range(x.bit_length()+2):
        row = 2*state + ((x >> j) & 1)
        state, bit = divmod(40338 // (6**row) % 6, 2)
        raw += bit << j
    return raw // 2


def depth(x):
    if x % 32 in (14, 21):
        return 1 + depth(4*(x//32) + (1 if x % 32 == 14 else 2))
    return 0


def scores(x):
    """Compute the two selected measurements and D without reader tables."""
    phase, defect = x % 2, 0
    word = bin(x//4)[:1:-1] if x >= 4 else ""
    for b in word:
        defect += phase*(1-int(b))
        phase = 1-phase*int(b)
    # Find the first zero in positions with the required parity.
    end = next(j for j, b in enumerate(word+"00") if b == "0" and j % 2 == x % 4 - 1)
    return dict(finite=word[:end].count("1"), padded=end, width=x.bit_length(),
                depth=depth(x), D=defect)


class DepthSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = d221.check()
        cls.traces = []
        for seed in range(4096):
            if seed % 4 in (1, 2):
                orbit = [seed]
                for _ in range(8):
                    orbit.append(tick(orbit[-1]))
                cls.traces.append(orbit)
        cls.scores = {x: scores(x) for x in {x for row in cls.traces for x in row}}

    def test_both_complete_rankings(self):
        self.assertEqual(self.report["block"], dict(length=3, map=[[1, 14], [2, 21]]))
        for name, expected in (("finite", 81), ("padded", 12)):
            arm = self.report["arms"][name]
            defined, fits = enumerate_readers(name == "padded")
            self.assertEqual(arm["tested"], 3**2 + 4*5**4)
            self.assertEqual(arm["defined"], defined)
            self.assertEqual(len(fits), expected)
            self.assertEqual(arm["fits"], fits)

    def test_winners_and_repeated_insertions(self):
        for name, gain in (("finite", 2), ("padded", 3)):
            winner = self.report["arms"][name]["fits"][0]
            self.assertEqual(winner["gain"], gain)
            for seed in (1, 2, 5, 6, 65, 9, 2**513+2, 2**290-3):
                x = seed
                for k in range(12):
                    found = search.measure(winner["edges"], winner["start"][x % 4 - 1],
                                           x // 4, name == "padded")
                    self.assertEqual(found, scores(x)[name])
                    self.assertEqual(found, scores(seed)[name] + k*gain)
                    self.assertEqual(search.depth(self.report["block"], 2, x), depth(seed)+k)
                    x = 8*x + 7 - x % 4

    def test_observed_rise_above_initial_depth(self):
        sample = self.report["sample"]
        self.assertEqual((sample["limit"], sample["ticks"], sample["starts"]), (4096, 8, 2048))
        rises = []
        for row in self.traces:
            ds = [self.scores[x]["depth"] for x in row]
            self.assertEqual(ds, sorted(ds))
            rises.append(ds[-1] - ds[0])
        self.assertEqual(sample["rises"], sum(r > 0 for r in rises))
        self.assertEqual(sample["largestRise"], max(rises))
        self.assertEqual(sample["firstLargest"], self.traces[rises.index(max(rises))])

    def test_all_576_first_failures(self):
        for label in ("finite", "padded", "width", "depth"):
            if label in ("width", "depth"):
                witnesses = self.report["sample"][label]
            else:
                witnesses = self.report["arms"][label]["challenges"]
            expected = []
            for a, j, rule in product(range(9), range(1, 9), ("start", "window")):
                for row in self.traces:
                    values = [self.scores[v][label] + a*self.scores[v]["D"] for v in row[:j+1]]
                    bound = max(values[:-1]) if rule == "window" else values[0]
                    if values[-1] > bound:
                        expected.append(dict(a=a, j=j, rule=rule, x=row[0], lhs=values[-1], rhs=bound))
                        break
                else:
                    self.fail((label, a, j, rule))
            self.assertEqual(witnesses, expected, label)

    def test_frozen_proof_inputs(self):
        from hashlib import sha256
        from oel import d221lean
        selected = d221.PUBLIC / "D221Selected.lean"
        self.assertEqual(d221lean.render(self.report), selected.read_text())
        pin = sha256(d221.REPORT.read_bytes()).hexdigest()
        package = (d221.ROOT / "wolfram" / "D221Depth.wl").read_text()
        self.assertIn(f'published="{pin}"', package)

    def test_controls(self):
        # An unreachable zero loop still violates totality from every state.
        self.assertFalse(search.total([-1, -1, 2, -1]))
        with self.assertRaisesRegex(ValueError, "zero padding"):
            search.measure([2, -1, 0, -1], 0, 0, True)
        # A surviving finite challenge has no claimed witness.
        result = search.challenges([[1]*9], {1: 0}, {1: 0})
        self.assertEqual(len(result), 144)
        self.assertTrue(all(c["x"] is c["lhs"] is c["rhs"] is None for c in result))
        with self.assertRaisesRegex(ValueError, "no neutral insertion"):
            search.search(dict(rows=self.report["rows"]), dict(kind="block", pick=0, width=2, limit=3))
        with patch.object(d221, "REPORT") as archive:
            archive.read_text.return_value = "{}"
            with self.assertRaisesRegex(ValueError, "report differs"):
                d221.check()
