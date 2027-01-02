"""Protocol boundaries and independent checks on the unedited finder outputs."""
from contextlib import nullcontext
import json
import os
import unittest
from unittest.mock import patch

from oel import d222tasks, examiner as gate, examfinders as trial, examsearch


def stacked_map(data, depth):
    """Map each reachable stack of scanner states to one submitted reader state.

    Return None if two prefixes leading to the same stack get different
    reader states. Compare both outgoing labels and the initial state.
    """
    table = d222tasks.rows(trial.CONTROL)
    mapping, queue = {(): 0}, [()]
    for stack in queue:
        node = mapping[stack]
        for v in (0, 1):
            label, out = [], v
            for q in stack:
                state, out = table[2*q + out]
                label.append(state)
            if len(stack) < depth:
                label.append(table[out][0])
            dest = tuple(label)
            move = abs(data[node][v]) if node < len(data) and len(data[node]) > v else 0
            if dest in mapping:
                if mapping[dest] != move:
                    return None
            else:
                mapping[dest] = move
                queue.append(dest)
    return mapping


class Protocol(unittest.TestCase):
    def test_frozen_messages(self):
        rule, sources = trial.inputs()
        self.assertEqual(list(sources), ["F1", "F2", "F3"])
        self.assertEqual(len(set(sources.values())), 3)
        text = (trial.HERE / "prompt.txt").read_text()
        self.assertIn(rule["check"], text)
        for hint in (rule["proof"], "14247", "reader14247", "seven-tick", "cert.py"):
            self.assertNotIn(hint, text)
        self.assertNotIn(trial.CONTROL, examsearch.INTERMEDIATE)
        self.assertEqual(len(set(examsearch.INTERMEDIATE)), 13)

    def test_failure_before_or_after_return(self):
        err = gate.ExamError("resource", "wall time limit")
        with (patch.object(examsearch, "find", side_effect=[err, dict(code=0, data=[[]])]),
              patch.object(gate, "apply", side_effect=err) as apply):
            failed = trial._case(None, "F1", 0)
            self.assertIsNone(failed["finite"])
            self.assertEqual((failed["stage"], failed["status"]), ("search", "resource"))
            apply.assert_not_called()
            limited = trial._case(None, "F1", 0)
            self.assertEqual((limited["stage"], limited["status"]), ("evidence", "resource"))
            self.assertTrue(limited["finite"])
            self.assertEqual(limited["data"], [[]])
            apply.assert_called_once()
        with patch.object(examsearch, "find", side_effect=gate.ExamError("unavailable", "no compiler")):
            with self.assertRaises(gate.ExamError):
                trial._case(None, "F1", 0)

    def test_smoke_precedes_both_groups_and_all_sources_are_unchanged(self):
        _, sources = trial.inputs()
        calls, smokes = [], []
        def simulate(session, name, code, **options):
            self.assertEqual(smokes, list(sources.values()))
            if name == "reference":
                self.assertEqual((code, options), (trial.CONTROL, {}))
                return dict(data=[], status="proved", finite=True)
            self.assertEqual(options["source"], sources[name])
            calls.append((name, code))
            return dict(code=code)
        with (patch.object(examsearch, "smoke", side_effect=smokes.append),
              patch.object(examsearch, "engine", side_effect=lambda: nullcontext(None)),
              patch.object(gate, "library", return_value=nullcontext(None)),
              patch.object(gate, "admit", return_value=nullcontext(None)),
              patch.object(trial, "_case", side_effect=simulate)):
            trial.replay()
        self.assertEqual(calls, [(a, c) for a in sources for c in examsearch.INTERMEDIATE] +
                         [(a, trial.CONTROL) for a in sources])
        with (patch.object(examsearch, "smoke", side_effect=gate.ExamError("rejected", "error")),
              patch.object(trial, "_case") as evaluate, self.assertRaises(gate.ExamError)):
            trial.replay()
        evaluate.assert_not_called()

    def test_published_outcomes(self):
        report = gate.load(trial.HERE / "results.json", 8 << 20)
        self.assertEqual((report["version"], report["spent"], report["credit"]), (1, 0, False))
        self.assertEqual(report["promptSHA256"], trial.PROMPT)
        self.assertEqual(report["ruleSHA256"], trial.RULE)
        self.assertEqual(report["control"], trial.CONTROL)
        self.assertEqual(report["panel"], list(examsearch.INTERMEDIATE))
        self.assertEqual([a["id"] for a in report["agents"]], list(trial.AGENTS))
        _, sources = trial.inputs()
        for agent in report["agents"]:
            name = agent["id"]
            self.assertEqual(agent["drafts"], [dict(sha256=trial.AGENTS[name], bytes=len(sources[name]),
                                                    status="frozen", diagnostic="")])
            self.assertEqual([r["code"] for r in agent["panel"]], report["panel"])
            self.assertEqual(agent["control"]["code"], report["control"])
            for case in agent["panel"] + [agent["control"]]:
                data = case["data"]
                if data is None:
                    self.assertEqual(case["stage"], "search")
                    self.assertIn(case["status"], ("miss", "resource", "rejected"))
                    for field in ("states", "finite", "rows", "integers"):
                        self.assertIsNone(case[field])
                else:
                    self.assertEqual(case["stage"], "evidence")
                    self.assertIn(case["status"], ("proved", "resource", "rejected"))
                    self.assertEqual((case["rows"], case["integers"]), (len(data), sum(map(len, data))))
                    self.assertEqual((case["states"], case["finite"]), trial.finite(case["code"], data))
                    if case["status"] == "proved":
                        self.assertTrue(case["finite"])
        self.assertEqual(report["reference"], dict(code=14247, stage="evidence", status="proved",
                                                   states=136, rows=237, integers=2261, finite=True))

    def test_original_run_and_seven_tick_readers(self):
        # Check the archived run. A replay on another host can hit different limits.
        report = gate.load(trial.HERE / "results.json", 8 << 20)
        for i, agent in enumerate(report["agents"]):
            stops = {11502, 23649, 28940} if i == 2 else set()
            for case in agent["panel"]:
                self.assertEqual((case["stage"], case["status"]),
                                 ("search", "resource" if case["code"] in stops else "miss"))
        first, second, third = [a["control"] for a in report["agents"]]
        self.assertEqual((third["stage"], third["status"]), ("search", "resource"))
        for case, counts in ((first, (322, 583, 4115)), (second, (336, 605, 4576))):
            self.assertEqual((case["stage"], case["status"], case["finite"]),
                             ("evidence", "resource", True))
            self.assertEqual((case["states"], case["rows"], case["integers"]), counts)
            self.assertEqual(case["data"][0][5], 117)
            self.assertIsNone(stacked_map(case["data"], 6))

        # Every reachable prefix maps consistently to the same state on
        # each reader. F1 identifies some F2 states, preserving heads and edges.
        x, y = first["data"], second["data"]
        a, b = stacked_map(x, 7), stacked_map(y, 7)
        self.assertEqual(a.keys(), b.keys())
        self.assertEqual(len(b), 336)
        quotient = {b[k]: a[k] for k in b}
        self.assertEqual(set(quotient), set(range(336)))
        self.assertEqual(set(quotient.values()), set(range(322)))
        for i, j in quotient.items():
            self.assertEqual([quotient[t] for t in y[i][:2]], x[j][:2])
            self.assertEqual(set(y[i][6:]), set(x[j][6:]))
        self.assertEqual({(quotient[r[2]], r[3], quotient[r[4]]) for r in y},
                         {tuple(r[2:5]) for r in x})

    def test_finite_check_and_reference(self):
        data = json.loads(trial._pinned(trial.HERE / "reference.json", trial.REFERENCE))
        self.assertEqual((len(data), sum(map(len, data))), (237, 2261))
        self.assertEqual(trial.finite(14247, data), (136, True))
        stack = stacked_map(data, 7)
        self.assertEqual((len(stack), len(set(stack.values()))), (336, 136))
        data[0][5] = 0
        self.assertEqual(trial.finite(14247, data), (136, False))
        self.assertEqual(trial.finite(0, [[]]), (1, True))
        self.assertEqual(trial.finite(0, []), (1, False))
        self.assertEqual(trial.finite(0, [[-1]]), (2, False))


@unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
class Replay(unittest.TestCase):
    def test_synthetic_and_known_witness(self):
        rule, sources = trial.inputs()
        for source in sources.values():
            examsearch.smoke(source)
        with gate.library() as bank, gate.admit(bank, rule) as session:
            reference = trial._case(session, "reference", trial.CONTROL)
            self.assertEqual(reference["status"], "proved")
            self.assertTrue(reference["finite"])
