"""Arithmetic, evidence construction, archive integrity and optional Lean replay."""
import os
import unittest
from unittest.mock import patch

from oel import a4finders as trial, a4pack, a4trace, a4width, examiner as gate, scanner
from oel.examsandbox import ExamError


def old_graph(code):
    d = gate.load(trial.prior.HERE / "results.json", 1 << 20)
    slot = next(s for s in d["slots"] if s["id"] == "A4")
    case = next(s for s in [slot["selfTest"], *slot["panel"]] if s["code"] == code)
    data = case["data"]
    es = [e for e in data[4:] if len(e) == 4]
    return " ".join(map(str, [len(data[1])-1, len(data[2]), len(es), *data[2],
                              *(i for e in es for i in e)]))


def report():
    return gate.load(trial.HERE / "results.json", 32 << 20)


class Protocol(unittest.TestCase):
    def test_graph(self):
        for c in trial.CONTROLS:
            g = old_graph(c)
            n, f, edges = a4pack.parse(g)
            seeds, v, finals, order, *body = a4pack.construct(c, g)
            self.assertEqual(f, finals)
            self.assertEqual(sorted(order), list(range(n)))
            self.assertEqual(body[:len(edges)], list(map(list, edges)))
            self.assertIn(0, seeds)
            self.assertTrue(all(i + 2*v[t+1] <= v[s+1] + v[0]*j for s,i,j,t in edges))
        with self.assertRaises(ExamError) as err:
            a4pack.parse("NONE")
        self.assertEqual(err.exception.status, "miss")
        bad = ["", "3 1 0 1", "3 1 8 1 " + "0 0 0 1 "*8, "02 1 *", g + " 9",
               g.replace(" 0 0 0 1 ", " 0 2 0 1 ", 1)]
        for x in bad:
            with self.subTest(x=x[:30]), self.assertRaises(ExamError):
                a4pack.parse(x)

    def test_zero_partner_path(self):
        # Critical edge at depth 62 fits, one further place overflows.
        chain = [(i, 0, 0, i+1) for i in range(62)] + [(62, 1, 0, 63)]
        self.assertEqual(a4pack.prices(64, chain)[0], 2**62)
        self.assertEqual(a4pack.prices(2, [(0,0,0,0)])[0], 0)
        for edges in [chain + [(63,0,0,0)], chain + [(64,0,0,0)], [(0,1,0,0)]]:
            with self.assertRaisesRegex(ExamError, "zero-partner"):
                a4pack.prices(65, edges)

    def test_simulation_rejection(self):
        edges = [(s,i,j,j+1) for i in range(2) for j in range(2) for s in (0,i+1)]
        # Shift alone has bounded fibres but is not closed on these tables.
        for c in trial.TARGETS:
            with self.assertRaisesRegex(ExamError, "simulation"):
                a4pack.simulate(scanner.table(trial.prior.d222tasks.rows(c)),3,[1],edges)

    def test_scope(self):
        with self.assertRaises(ValueError):
            trial.verify((None, "altered"), 321, [])
        with self.assertRaises(ValueError):
            trial.verify((None, trial.THEOREM), 0, [])
        with patch.object(trial, "pins", return_value={}), self.assertRaises(ValueError):
            trial.check()
        with patch.object(trial, "run_child", return_value="NONE"), \
             patch.object(trial, "verify") as verify:
            self.assertEqual(trial.attempt(None, None, 321)["status"], "miss")
            verify.assert_not_called()
        with patch.object(trial, "run_child", side_effect=ExamError("unavailable","host")):
            with self.assertRaises(ExamError):
                trial.attempt(None, None, 321)

    def test_traces(self):
        rows = gate.load(trial.HERE/"traces.json")
        self.assertEqual([t["code"] for t in rows], [c for c in trial.TARGETS for _ in range(8)])
        self.assertTrue(all(t["path"][0] == [3,8] and t["reason"] == "expansion stopped"
                            for t in rows))
        self.assertEqual(rows[0]["path"][-1], [48,227])
        self.assertEqual(rows[8]["path"][-1], [48,268])
        self.assertIn(b"def explain", a4trace.source())

    def test_archive(self):
        trial.check()
        d = report()
        self.assertEqual([d["rule"],d["theorem"],d["spent"],d["credit"]],
                         [trial.PIN,trial.THEOREM,0,False])
        self.assertEqual((d["seconds"],d["mib"]),(30,2048))
        self.assertEqual(d["sources"], trial.sha(trial.HERE/"sources.json"))
        self.assertEqual(tuple(d["targets"]), trial.TARGETS)
        self.assertEqual(tuple(d["controls"]), trial.CONTROLS)
        self.assertEqual(tuple(m["name"] for m in d["methods"]), trial.METHODS)
        proved = {}
        for m in d["methods"]:
            self.assertEqual(tuple(t["code"] for t in m["cases"]), trial.CODES)
            for t in m["cases"]:
                states = {"search": ("miss","resource","rejected"),
                          "conversion": ("resource","rejected"),
                          "evidence": ("resource","rejected","proved")}
                self.assertIn(t["status"],states[t["stage"]])
                self.assertEqual("data" in t,t["stage"] == "evidence")
                if "data" in t:
                    self.assertEqual(t["data"], a4pack.construct(t["code"],t["graph"]))
                if t["status"] == "proved":
                    proved[m["name"], t["code"]] = len(t["data"][1])-1, sum(map(len, t["data"]))
                else:
                    self.assertEqual((t["stage"], t["status"]), ("search", "miss"))
        self.assertEqual(proved, {
            ("iris", 37550): (5, 168), ("iris", 321): (5, 218),
            ("cedar", 37550): (4, 196), ("cedar", 321): (4, 181),
            ("mica", 37550): (7, 279), ("mica", 321): (9, 328),
            ("predicates", 37550): (29, 858),
        })
        wl = (trial.LAB / "wolfram/A4Finders.wl").read_text()
        for path in [trial.RULE, *(trial.HERE / name for name in
                    ("sources.json","traces.json","results.json"))]:
            self.assertIn(trial.sha(path), wl)

    def test_orbit_examples(self):
        for c, ns, widths in [
            (13820, [5,21,85,341], [(15,11),(50,43),(178,171),(693,683)]),
            (40554, [6,26,106,426], [(16,13),(57,53),(221,213),(862,853)]),
        ]:
            rows = scanner.table(trial.prior.d222tasks.rows(c))
            for t, n, expected in zip((2,4,6,8),ns,widths):
                y = (1 << t)*(1+2*((4**n-1)//3))-1
                for x, ones, width in zip((2*y+1, y), (t+1, t), expected):
                    direct = [z.bit_length() for z in scanner.orbit(rows, x, t)]
                    self.assertEqual(direct[-1], width)
                    self.assertEqual(a4width.widths(c, ones, n, t), direct)

    def test_exact_obstruction(self):
        self.assertEqual(tuple(c for c, _, _ in a4width.CASES), trial.TARGETS)
        for c, n, gap in a4width.CASES:
            x = a4width.widths(c, 65, n, 64)
            y = a4width.widths(c, 64, n, 64)
            self.assertEqual((x[0],y[0]), (65+2*n,64+2*n))
            self.assertEqual(y[-1], 2*n+1)
            self.assertEqual(x[-1]-y[-1], gap)
            self.assertGreater(gap, (a4pack.CAP-1).bit_length())
        with self.assertRaises(ValueError):
            a4width.widths(13820, 63, 1, 64)


@unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
class Replay(unittest.TestCase):
    def test_frozen_finder_traces(self):
        self.assertEqual(a4trace.traces(), gate.load(trial.HERE/"traces.json"))

    def test_proofs(self):
        # Replay evidence only. No C++ compilation or search in CI.
        with trial.admitted() as session:
            for m in report()["methods"]:
                for t in m["cases"]:
                    if t["status"] == "proved":
                        with self.subTest(method=m["name"],code=t["code"]):
                            trial.prior.retry(lambda: trial.verify(session,t["code"],t["data"]), {})
