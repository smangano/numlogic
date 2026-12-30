"""D2.5 supervision from D2.4 evidence, without running a new search."""
from copy import deepcopy
import unittest

import d2
from oel import d2journal, d25labels
from oel.__main__ import read


def mirror():
    """Two necessary clauses from the hand control, with synthetic ancestry."""
    task = read(d2.EXAMPLES / "evolution-plan.json")["tasks"][5]
    control = read(d2.EXAMPLES / "evolution-controls.json")[5]
    winner = control["candidate"]
    left, right = winner["clauses"]
    aux = winner["aux"]
    log = []

    def add(clauses, parents, status="step", helper=aux):
        log.append(dict(i=len(log)+1, parents=parents, status=status,
                        candidate=dict(clauses=clauses, aux=helper)))

    add([left], [], helper=[1, 1, 1])  # wrong auxiliary fold
    add([left], [])
    add([right], [])
    add([left], [1, 2], "duplicate")   # ancestors can pass through duplicates
    add([left, right], [3, 4], "proved")
    run = dict(task="Mirror", method="guided", seed=0, first=5, log=log, winner=winner)
    report = dict(plan=dict(tasks=[task]), runs=[run])
    tests = [dict(keep=[i], status="step",
                  step=dict(before=[0, 0, 1, i-1], bit=1, after=[0, 1, 0, i-1]))
             for i in (1, 2)]
    group = dict(task="Mirror", candidate=winner, uses=[["guided", 0, 5]], subsets=tests)
    audit = dict(format="oel.d24.deletions.v1", report_id=d2journal.digest(report), groups=[group])
    return report, audit


class Labels(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = read(d2.EXAMPLES / "evolution.json")
        cls.audit = read(d2.EXAMPLES / "evolution-deletions.json")

    def test_exact_labels_and_lineage(self):
        rows, edges = d25labels.extract(self.report, self.audit, [])
        keys = [(r["task"], d2journal.encode(r["candidate"])) for r in rows]
        self.assertEqual(keys, sorted(set(keys)))
        self.assertEqual(len(rows), 3117)
        self.assertTrue(all(r["candidate"]["clauses"] for r in rows))
        self.assertEqual(sum(r["winner"] for r in rows), 12)
        self.assertEqual(sum(r["retained"] for r in rows), 6)
        self.assertFalse(any(r["winner"] and r["retained"] for r in rows))
        self.assertEqual(len(edges), 7)
        # #5 has a clause also present in #33, but #33 survives its removal.
        self.assertEqual([(e["ancestor"], e["clause"]) for e in edges
                          if e["task"] == "Ratio" and e["first"] == 33], [(3, 1), (16, 1)])

    def test_held_out_history_does_not_supply_labels(self):
        exclude = ["Ratio", "Doubling"]
        expected = d25labels.extract(self.report, self.audit, exclude)
        self.assertTrue(all(r["task"] not in exclude and not r["retained"] for r in expected[0]))
        self.assertEqual(expected[1], [])
        report = dict(self.report, runs=[r for r in self.report["runs"] if r["task"] not in exclude])
        audit = dict(self.audit, report_id=d2journal.digest(report),
                     groups=[g for g in self.audit["groups"] if g["task"] not in exclude])
        self.assertEqual(d25labels.extract(report, audit, []), expected)

    def test_shared_helper_and_duplicate_ancestry(self):
        report, audit = mirror()
        self.assertEqual([(e["ancestor"], e["clause"]) for e in d25labels.credits(report, audit, [])],
                         [(2, 1), (3, 2)])
        rows = d25labels.examples(report, audit, [])
        self.assertEqual(len(rows), 4)
        self.assertEqual(sum(r["retained"] for r in rows), 2)
        # Exact text by itself confers no credit beyond the parent graph.
        log = report["runs"][0]["log"]
        log[3]["parents"] = [1]
        audit["report_id"] = d2journal.digest(report)
        self.assertEqual([e["ancestor"] for e in d25labels.credits(report, audit, [])], [3])

    def test_reject_unbound_or_dishonest_deletions(self):
        report, audit = mirror()
        with self.assertRaises(ValueError):
            d25labels.examples(report, dict(audit, report_id="0"*64), [])
        for change in (lambda g: g["uses"].clear(), lambda g: g["subsets"].pop(),
                       lambda g: g["subsets"][0].update(step=None),
                       lambda g: g["subsets"][0]["step"].update(bit=0),
                       lambda g: g["subsets"][0]["step"].update(before=[0, 0, 1, 1])):
            bad = deepcopy(audit)
            change(bad["groups"][0])
            with self.assertRaises(ValueError):
                d25labels.credits(report, bad, [])
