"""Cross-check the finite obstruction against literal D2.4 atom and pair tests."""
from itertools import product
import unittest

import d2
from oel import d24lang, d24search, d25bmin
from oel.__main__ import read


# The inductive region is L >= 0 with R-L >= 1 in state 0 and >= 2 in state 1.
SPLIT = dict(name="Split", start=[0, 0, 1], rows=[
    [1, [1, 0, 1], [0, 1, 2]], [0, [0, 0, 0], [-2, 2, -1]],
    [0, [1, 0, 1], [-1, 2, -2]], [1, [2, 0, 0], [5, 0, 2]]])


def negatives(task):
    answers = []
    for s, l, r in product(range(2), range(-4, 7), range(-4, 7)):
        if l > r:
            continue
        machine = dict(task, start=[s, l, r])
        for word in [[0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]:
            _, a, b, _ = d24lang.trace(machine, word)[-1]
            if a > b:
                answers.append([s, l, r, word])
                break
    return answers


def literal_counts(task):
    """No threshold reduction, no mask dominance, every shared auxiliary."""
    atoms = [(g, *v, m, d) for g in (-1, 0, 1) for v in d24search.VECTORS
             for m in (0, 2, 3) for d in (range(m) if m else d24search.BOUNDS)]
    bad = [(s, l, r, h) for s, l, r, _ in negatives(task) for h in (-1, 0, 1)]
    for aux in d24search.AUX:
        points = [d24lang.trace(task, list(w), aux)[-1] for n in range(5)
                  for w in product(range(2), repeat=n)]
        masks = {(1 << len(bad))-1}
        for c in atoms:
            if all(d24lang.holds([c], p) for p in points):
                masks.add(sum(1 << i for i, p in enumerate(bad) if d24lang.holds([c], p)))
        yield min(map(int.bit_count, masks)), min((x & y).bit_count() for x in masks for y in masks)


class Minimum(unittest.TestCase):
    def test_bounds_against_every_admissible_pair(self):
        bad = d25bmin.bad_states(SPLIT)
        self.assertEqual(bad, negatives(SPLIT))
        self.assertTrue(any(len(w) == 2 for *_, w in bad))
        counts = list(literal_counts(SPLIT))
        self.assertEqual(len(counts), 16)
        # In this example a helper that sums digit weights comes closest.
        self.assertEqual({p for _, p in counts}, {12, 17, 18})
        closest = [3*len(bad), min(x for x, _ in counts), min(y for _, y in counts)]
        for k, n in enumerate(closest, 1):
            self.assertEqual(d25bmin.certify(SPLIT, k),
                             dict(positives=31, bad=89, lower=k, helpers=16, closest=n))

    def test_known_shorter_proofs(self):
        cases = read(d2.EXAMPLES / "evolution-plan.json")["tasks"]
        for task in cases:
            name = task["name"]
            with self.subTest(name=name):
                if name in ("Plain", "False start", "Broken phase"):
                    self.assertIsNone(d25bmin.certify(task, 1))
                elif name == "Two phases":
                    self.assertEqual(d25bmin.certify(task, 2)["closest"], 30)
                    self.assertIsNone(d25bmin.certify(task, 3))
                else:
                    # Mirror has a two-clause reference but admits one clause.
                    self.assertIsNotNone(d25bmin.certify(task, 1))
                    self.assertIsNone(d25bmin.certify(task, 2))

    def test_vacuous_guard_and_boundary(self):
        # State 1 is unreachable. It violates the goal on either bit. Two
        # opposite inequalities there can reject every bad state.
        task = dict(name="Vacuous", start=[0, 0, 0], rows=[
            [0, [1, 0, 0], [0, 1, 0]], [0, [1, 0, 0], [0, 1, 0]],
            [1, [0, 0, 1], [0, 0, 0]], [1, [0, 0, 1], [0, 0, 0]]])
        self.assertEqual(d25bmin.bad_states(task), negatives(task))
        self.assertEqual(d25bmin.certify(task, 1)["bad"], 66)
        self.assertIsNone(d25bmin.certify(task, 3))

    def test_invalid_inputs(self):
        for k in (0, 4, True, 1.0):
            with self.assertRaises(ValueError):
                d25bmin.certify(SPLIT, k)
        with self.assertRaises(ValueError):
            d25bmin.certify(dict(SPLIT, rows=SPLIT["rows"][:3]), 2)
