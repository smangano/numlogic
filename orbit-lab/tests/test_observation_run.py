"""M06 end-to-end checks with the known M05 prefix and portable files."""

import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import Rule, historical
from orbitlab import observation_run as run
from orbitlab.observers import Budget, Transcript, score
from orbitlab.ranking import aggregate


LAB = Path(__file__).resolve().parents[1]
HANDLE = "efab123400002222"


def read(directory, name):
    return json.loads((directory / (name + ".json")).read_text(encoding="utf-8"))


def command(*args):
    return subprocess.run([sys.executable, "-B", "-m", "orbitlab", "observe", *args],
                          cwd=LAB, capture_output=True, encoding="utf-8", timeout=30)


class AccessTests(unittest.TestCase):
    def test_bad_requests_spend_no_ticks(self):
        pair = (Rule("left", "x"), Rule("right", 1))
        grant = Budget("small", (4, 5), 8, 16, 2)
        with patch.object(run, "_step", side_effect=AssertionError("unauthorized query")):
            for handle, rules, budget, starts, ticks in [
                ("Pair 3729", pair, grant, grant.starts, 2),
                (HANDLE, pair + pair[:1], grant, grant.starts, 2),
                (HANDLE, pair, None, grant.starts, 2),
                (HANDLE, pair, grant, (4, 8), 2),
                (HANDLE, pair, grant, (4, 5), 3),
                (HANDLE, pair, grant, (4, 4), 2),
            ]:
                with self.assertRaises(ValueError):
                    run.collect(handle, rules, budget, starts, ticks)

    def test_labels_lineage_and_side_names_cannot_change_scores(self):
        grant = Budget("small", (4, 5), 8, 16, 2)
        views = []
        for name in ("pair 24, hit, edit 3", "pair 12, miss, edit 9"):
            rules = (Rule(name, "x"), Rule(name, ["shr", "x", 1]))
            t = run.collect(HANDLE, rules, grant, grant.starts, 2)
            views.append(run._observe(t))
        self.assertEqual(views[0], views[1])
        # Change the evaluator's label, number and family after observation.
        scores = {HANDLE: {"small": 2, "probes": 0, "source": 1}}
        def evaluate(first, number, family):
            record = {"first": first, "number": number, "probed": [False, False]}
            return run._join({HANDLE: (record, 0)}, scores,
                             {HANDLE: (False, [False, False])}, {HANDLE: (family, "literal")})[0]
        a = evaluate([256, None], 1, "f1")
        b = evaluate([None, None], 2, "f2")
        self.assertNotEqual(a["hit"], b["hit"])
        self.assertEqual((a["scores"], a["ranks"]), (b["scores"], b["ranks"]))

    def test_wrong_member_flagged_stops_evaluation_even_if_the_totals_match(self):
        record = {"number": 24, "first": [None, 3641], "probed": [False, True]}
        scores = {HANDLE: {"small": 1, "probes": 26, "source": 0}}
        results = {HANDLE: (True, [True, False])}
        families = {HANDLE: ("family", "operator")}
        self.assertTrue(run._join({HANDLE: (record, 1)}, scores, results, families)[0]["probe_flag"])
        with self.assertRaisesRegex(ValueError, "pair 24"):
            run._join({HANDLE: (record, 0)}, scores, results, families)

    def test_shared_queries_and_exact_charges(self):
        starts = run.SMALL_GRANT.starts
        self.assertEqual(len(set(starts)), 64)
        self.assertEqual([a ^ b for a, b in zip(starts[::2], starts[1::2])],
                         [1 << bit for bit in range(8)] * 4)
        costs = run._costs(1)
        for budget in run.GRANTS:
            counter = []
            def record(x):
                counter.append(x)
                return x
            pair = (Rule("left", "x"), Rule("right", "x"))
            with patch.object(run, "_step", return_value=record):
                t = run.collect(HANDLE, pair, budget, budget.starts, 32)
                result = run._observe(t)
            c = costs[budget.access]
            self.assertEqual(len(counter), c["ticks"])
            self.assertEqual(counter[::32], c["starts"] * 2)
            self.assertEqual(len(result["sides"][0]["states"]), 33)
            self.assertEqual(result["sides"][0]["summary"]["repeats"], len(budget.starts))
            self.assertEqual(c["label_checks"], 0)

    def test_large_intermediate_after_descent_remains_visible(self):
        grant = Budget("small", (2, 3), 8, 16, 32)
        pair = (Rule("left", ["parity", ["shl", "x", 80], 1]), Rule("right", 0))
        t = run.collect(HANDLE, pair, grant, grant.starts, 32)
        result = run._observe(t)
        self.assertEqual(t.histories[0][0][:3], (2, 1, 1 << 80))
        self.assertEqual(result["sides"][0]["states"][1], str(3 << 80))
        self.assertEqual(result["sides"][0]["summary"]["peak_bits"], 82)


class CommandTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.out = cls.work / "sample with spaces"
        result = command("--quick", "--output", cls.out)
        if result.returncode or result.stderr:
            raise AssertionError(result.stderr)
        cls.report = json.loads(result.stdout)
        records = io.BytesIO()
        cls.prefix = historical.replay("quick", records=records)
        cls.raw = records.getvalue()
        cls.records = list(map(json.loads, cls.raw.splitlines()))

    def test_quick_results_and_post_evaluation_costs(self):
        self.assertEqual(self.report, read(self.out, "report"))
        self.assertEqual(self.report["evaluation"]["new_pair_checks"], 128)
        self.assertEqual(self.report["pool"]["records_sha256"], hashlib.sha256(self.raw).hexdigest())
        self.assertEqual(self.report["costs"]["small"]["ticks"], 128 * 2 * 64 * 32)
        self.assertEqual(self.report["costs"]["probes"]["starts"], self.prefix["probes"]["special"])
        for access in ("random", "source"):
            self.assertEqual(self.report["costs"][access]["ticks"], 0)
        outcomes = read(self.out, "outcomes")
        groups = aggregate(outcomes["rows"])
        self.assertEqual(groups["by_family"], read(self.out, "families"))
        self.assertEqual(groups["by_edit"], self.report["by_edit"])
        self.assertEqual(groups["overall"], self.report["overall"])
        self.assertEqual(outcomes["overall"], self.report["overall"])
        self.assertEqual(outcomes["overall"]["probe_hits"], 1)
        self.assertEqual(outcomes["overall"]["top_1pct"], 2)
        self.assertEqual(outcomes["overall"]["auc"]["probes"], 1)
        self.assertEqual(outcomes["overall"]["expected_top_hits"]["random"], 20 / 128)
        self.assertEqual(read(self.out / "gallery", "outcomes")["overall"], groups["overall"])
        self.assertEqual(self.report["probe_overlap"], {
            "small_top": 100, "probe_missed_hits": 0, "extra_hits": 0, "expected_extra_hits": 0,
            "extra_pairs": [], "union_pairs": 100, "union_hits": 1,
        })
        self.assertEqual([r["number"] for r in outcomes["rows"] if r["hit"]], [24])

    def test_frozen_records_reproduce_every_score_rank_and_trace(self):
        data = self.work / "saved.jsonl"
        data.write_bytes(self.raw)
        other = self.work / "reused"
        result = command("--records", data, "--output", other)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["evaluation"]["new_pair_checks"], 0)
        for name in ("small", "probes", "outcomes", "families"):
            self.assertEqual(read(self.out, name), read(other, name))

    def test_no_hidden_fields_and_replay_all_permitted_traces(self):
        outcomes = {r["id"]: r for r in read(self.out, "outcomes")["rows"]}
        for grant in run.GRANTS:
            doc = read(self.out, grant.access)
            self.assertEqual(set(doc), {"format", "access", "starts", "ticks", "small_cutoff",
                                        "cutoff", "pool_size", "rows"})
            self.assertEqual([r["id"] for r in doc["rows"]], sorted(outcomes))
            self.assertEqual(tuple(doc["starts"]), grant.starts)
            for row in doc["rows"]:
                self.assertEqual(set(row), {"id", "score", "flagged", "sides"})
                result = outcomes[row["id"]]
                self.assertEqual(result["scores"][grant.access], row["score"])
                record = self.records[result["number"] - 1]
                trees = record["rules"] if result["parent_side"] == 1 else record["rules"][::-1]
                histories = []
                for side, tree in zip(row["sides"], trees):
                    self.assertEqual(set(side), {"states", "summary"})
                    rule = Rule("independent", tree)
                    traces = [rule.trace(x, 32) for x in grant.starts]
                    histories.append(traces)
                    selected = max(traces, key=lambda trace: max(trace).bit_length())
                    self.assertEqual(side["states"], list(map(str, selected)))
                checked = score(Transcript(row["id"], grant, histories))
                self.assertEqual(checked["score"], row["score"])
                self.assertEqual(checked["flagged"], row["flagged"])
                self.assertEqual(checked["summaries"], [s["summary"] for s in row["sides"]])

    def test_gallery_selected_by_each_grant_alone(self):
        selected = set()
        for grant in run.GRANTS:
            rows = read(self.out, grant.access)["rows"]
            saved = read(self.out / "gallery", grant.access)["rows"]
            first = rows[:32]
            top = sorted(rows[32:], key=lambda r: -r["score"])[:32]
            self.assertEqual(saved, sorted(first + top, key=lambda r: r["id"]))
            selected.update(r["id"] for r in saved)
        self.assertEqual([r["id"] for r in read(self.out / "gallery", "outcomes")["rows"]], sorted(selected))

    def test_no_partial_output_or_overwrite(self):
        invalid = self.work / "altered.jsonl"
        invalid.write_bytes(self.raw.replace(b"3641", b"3642", 1))
        target = self.work / "bad"
        for args in [(), ("--quick", "--full"), ("--records", invalid), ("--quick", "--records", invalid)]:
            result = command(*args, "--output", target)
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertFalse(target.exists())
        result = command("--quick", "--output", self.out)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(self.report, read(self.out, "report"))
        with patch.object(run, "_measure", side_effect=ValueError("stopped")):
            with self.assertRaisesRegex(ValueError, "stopped"):
                run.run_observers(target, mode="quick")
        self.assertFalse(target.exists())
        self.assertFalse(list(self.work.glob(".orbitlab-*")))


class NotebookExamplesTests(unittest.TestCase):
    def test_report_and_gallery_replay_against_saved_m05_rules(self):
        folder = LAB / "wolfram" / "observers"
        report = read(LAB / "tests" / "fixtures", "observers-full")
        outcomes = read(folder, "outcomes")
        self.assertEqual(outcomes["overall"], report["overall"])
        self.assertEqual(report["pool"]["records_sha256"], historical.FINGERPRINTS["full"]["records"])
        self.assertEqual(report["costs"], run._costs(20000))
        self.assertEqual(report["overall"]["top_hits"], dict(small=4, probes=20, source=0, random=0))
        overall = report["overall"]
        self.assertEqual(overall["top_1pct"], 200)
        self.assertEqual(overall["top_1pct_hits"], dict(small=17, probes=60, source=12, random=0))
        self.assertAlmostEqual(overall["expected_top_hits"]["source"], 20 * 11 / 132)
        self.assertEqual({k: round(v, 3) for k, v in overall["auc"].items()},
                         dict(small=0.676, probes=0.869, source=0.566, random=0.5))
        self.assertTrue(all(v is None for v in report["by_edit"]["literal"]["auc"].values()))
        overlap = report["probe_overlap"]
        self.assertEqual((overlap["probe_missed_hits"], overlap["extra_hits"]), (21, 10))
        self.assertEqual((overlap["union_pairs"], overlap["union_hits"]), (154, 69))
        self.assertAlmostEqual(overlap["expected_extra_hits"], 9 + 33 / 83)
        self.assertEqual(overlap["extra_pairs"][-1], {"number": 3729, "small_rank": 85})
        for key in ("pairs", "hits", "probe_hits", "probe_false_positives", "source_hits", "source_false_positives"):
            self.assertEqual(report["overall"][key], sum(group[key] for group in report["by_edit"].values()))
        cases = {row["id"]: row for row in outcomes["rows"]}
        saved = {row["number"]: row for row in read(LAB / "wolfram", "historical")["rows"]}
        self.assertEqual({n for n, r in saved.items() if not r["hit"]}, {2571, 19093})
        union = set()
        for grant in run.GRANTS:
            doc = read(folder, grant.access)
            self.assertEqual(doc["starts"], list(grant.starts))
            self.assertEqual(len(doc["rows"]), 64)
            checked = 0
            for row in doc["rows"]:
                case = cases[row["id"]]
                union.add(row["id"])
                self.assertEqual(row["score"], case["scores"][grant.access])
                if case["number"] in saved:
                    original = saved[case["number"]]
                    self.assertEqual((case["hit"], case["probe_flag"]), (original["hit"], original["flagged"]))
                    pair = original["comparison"]["pair"]
                    rules = [pair[side]["expr"] for side in ("parent", "child")]
                    obs, scores, family, kind = run._measure(row["id"], rules, case["parent_side"] - 1)
                    self.assertEqual(obs[grant.access], row)
                    self.assertEqual((scores, family, kind), (case["scores"], case["family_id"], case["edit_kind"]))
                    checked += 1
                else:
                    self.assertFalse(case["hit"] or case["probe_flag"])
            self.assertGreater(checked, 0)
        self.assertEqual(union, cases.keys())
