"""Check language reachability, proof binding and the experiment boundary."""

from copy import deepcopy
from itertools import islice
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import calibrate
from oel import driver, engine
from oel.counts import counts, enumerate_small
from oel.generate import (Search, canonical, directed, edit, fragment, fresh,
                          identity, normalize, proposal, replace)
from oel.interpreter import evaluate, measure
from oel.language import PROTOCOL, RULES, derive, describe
from oel.replay import replay
from oel.scanner import table
from oel.shapes import history, num, pairwise, translate
from protocol.freeze import verify


ROOT = PROTOCOL.parent
ROWS = [[0, 0], [0, 1]] * 3


class ProgramTests(unittest.TestCase):
    def test_protocol_and_true_cost_counts(self):
        self.assertEqual(verify(), json.loads((PROTOCOL / "hashes.json").read_text()))
        self.assertEqual(json.loads(canonical(RULES)), json.loads((PROTOCOL / "productions.json").read_text()))
        small = counts(RULES, 5)
        for sort, row in small.items():
            for n, expected in enumerate(row):
                trees = list(enumerate_small(RULES, sort, n))
                self.assertEqual(len(trees), expected, (sort, n))
                self.assertEqual(len({canonical(t) for t in trees}), expected)
                for tree in trees:
                    self.assertEqual(describe(tree, sort)[0], n)

    def test_every_public_derivation_and_independent_evaluation(self):
        for code, expected, tree in calibrate.references():
            cost, actions = describe(tree)
            self.assertEqual(derive([a[2] for a in actions]), tree)
            self.assertEqual(describe(json.loads(canonical(tree)))[0], cost)
            self.assertEqual(translate(tree, expected["rows"]), expected)
            with self.assertRaises(ValueError):
                derive([a[2] for a in actions[:-1]])
            f = measure(tree, table(expected["rows"]))
            for x in [*range(256), (1 << 512) + 3]:
                self.assertEqual(f(x), calibrate._independent_score(expected["args"], x), code)

    def test_endpoint_changes_and_unsupported_programs(self):
        for first in ([], [0, 1]):
            for last in ([], [3, 1]):
                tree = ["main", ["bound", history([1, 2], first, last), num(1), num(2), num(0)]]
                args = translate(tree, ROWS)["args"]
                for x in range(32):
                    self.assertEqual(evaluate(tree, table(ROWS), x)["value"],
                                     calibrate._independent_score(args, x))
                changed = deepcopy(tree)
                changed[1][1][2] = num(0)
                self.assertIsNone(translate(changed, ROWS))
        unknown = proposal(["main", ["forall", ["eq", num(0), num(0)]]])
        engine.evaluate_proposal(table(ROWS), unknown, [1, 2])
        self.assertEqual(unknown["verdict"], "unsupported")
        self.assertEqual(unknown["tree"][1][0], "forall")
        self.assertNotIn("packet", unknown)

    def test_measurement_identity_is_rechecked(self):
        _, claim, tree = next(calibrate.references())
        packet = driver.produce(claim)
        self.assertEqual(replay(claim["rows"], tree, packet)["verdict"], "verified")
        other = replace(tree, [1, 1, 2, 1, 2], ["b", 1])
        self.assertEqual(replay(claim["rows"], other, packet)["verdict"], "invalid")
        with self.assertRaises(ValueError):
            replay(claim["rows"], replace(tree, [1, 1, 3], num(0)), packet)
        self.assertEqual(replay(ROWS, tree, packet)["verdict"], "invalid")
        with self.assertRaises(ValueError):
            translate(["main", ["return", num(True), num(0), num(1)]], ROWS)

    def test_different_meanings_are_never_merged_by_samples(self):
        left = ["main", ["return", num(0), num(0), num(1)]]
        right = ["main", ["return", ["if", ["lt", num(5), ["num", ["input"]]], num(1), num(0)],
                          num(0), num(1)]]
        f, g = (measure(tree, table(ROWS)) for tree in (left, right))
        self.assertTrue(all(f(x) == g(x) for x in range(6)))
        self.assertNotEqual(f(6), g(6))
        self.assertNotEqual(normalize(left), normalize(right))
        self.assertNotEqual(identity(left), identity(right))

    def test_single_edit_is_independent_of_python_object_sharing(self):
        tree = ["main", ["bound", history([1, 2], [2, 4], [3, 1]), num(0), num(1), num(0)]]
        restored = json.loads(canonical(tree))
        for path, sort, *_ in describe(tree)[1]:
            if sort == "digit":
                changed = replace(tree, path, ["b", 0])
                self.assertEqual(changed, replace(restored, path, ["b", 0]))
                self.assertEqual(canonical(changed).count('["b",0]'), 1)
        self.assertEqual(tree, restored)

    def test_edits_and_history_replay(self):
        def history_for_seed(seed):
            rng = random.Random(seed)
            tree = fresh(rng)
            history = []
            for _ in range(24):
                original = deepcopy(tree)
                item = edit(rng, tree, fresh(rng) if rng.randrange(2) else None)
                self.assertEqual(tree, original)
                self.assertEqual(item["parents"][0], identity(tree))
                tree = item["tree"]
                self.assertEqual(describe(tree)[0], item["cost"])
                history.append(item)
            return history
        results = history_for_seed(32)
        self.assertEqual(results, history_for_seed(32))
        self.assertEqual({r["edit"] for r in results}, {"mutate", "exchange"})

    def test_shared_stream_and_versioned_fragments(self):
        a, b = [Search(name, random.Random(27)) for name in ("Reset", "Inherit")]
        r = Search("Random", random.Random(27))
        for i in range(20):
            item = a.draw()
            self.assertEqual(item, b.draw())
            if not i:
                self.assertEqual(r.draw(), item)
            item.update(signature=[1, 1], verdict="refuted", survived=i % 3)
            a.feedback(item)
            b.feedback(item)
        self.assertTrue(0 < len(a.library) <= 12)
        self.assertFalse(Search("Reset", random.Random(1), a.library).library)
        self.assertEqual(Search("Inherit", random.Random(1), a.library).library, a.library)
        bad = dict(fragment("digit", ["bit"]), version="forged")
        with self.assertRaises(ValueError):
            Search("Inherit", random.Random(1), [bad])

    def test_directed_pool_orders_by_cost(self):
        stream = directed(random.Random(16), [])
        batch = list(islice(stream, 24))
        self.assertEqual(sorted(i["cost"] for i in batch), [i["cost"] for i in batch])
        self.assertTrue(any(i["edit"] == "compose" for i in batch))

    def test_worker_does_not_read_evaluation_materials(self):
        # Same rows, different labels, examples and archived modules. The
        # temporary checkout contains only executable worker dependencies.
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            shutil.copytree(ROOT / "oel", folder / "oel")
            shutil.copytree(PROTOCOL, folder / "protocol")
            code = """import sys,random,json
from oel.engine import slot
from oel.generate import fresh
rng=random.Random(1203)
trees=[fresh(rng) for _ in range(24)]
data=[[0,0],[0,1]]*3
s=slot(data,'Random',10,1203,[0,1,3],work_limit=1)
assert not {'calibrate','run_controls','orbitlab','background'} & set(sys.modules)
print(json.dumps([trees,[a['tree'] for a in s['attempts']]]))
"""
            def run():
                return subprocess.check_output([sys.executable, "-B", "-c", code], cwd=folder)
            baseline = run()
            (folder / "examples").mkdir()
            (folder / "examples/references.json").write_text('{"machine": "changed"}')
            for mod in ("calibrate", "run_controls", "orbitlab", "background"):
                (folder / (mod + ".py")).write_text("raise RuntimeError('reference leak')")
            self.assertEqual(run(), baseline)
        with self.assertRaises(TypeError):
            engine.slot(ROWS, "Reset", 2, 12, [0], machine=321)

    def test_late_results_have_no_credit(self):
        _, claim, tree = next(calibrate.references())
        item = proposal(tree)
        with patch.object(engine, "cpu", return_value=20):
            engine.evaluate_proposal(table(claim["rows"]), item, [86], deadline=19)
        self.assertEqual(item["verdict"], "timeout")
        self.assertEqual(calibrate.summarize(dict(attempts=[dict(item, generation_ms=0)],
                         cpu_ms=20, overrun_ms=1, verdict="timeout"))["completed"], 0)
