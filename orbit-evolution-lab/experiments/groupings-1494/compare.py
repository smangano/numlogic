"""Post-lock comparison and independent replay. Reads only the new run files."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
from types import SimpleNamespace

from pilot import FROZEN, digest, encode, freeze, save_json
from oel.grouping_graph import Score, admits, verify
from oel.grouping_policy import eligible
from oel.grouping_product import certify, product
from oel.grouping_reader import Joint, Moore, normalize
from oel.grouping_search import BANDS, CUTS, DIRECT, RUNS, observation, rank, signature
from prove import prove, _cpu


def require(condition, error):
    if not condition:
        raise ValueError(error)


def read_joint(reader):
    return Joint(tuple(map(tuple, reader["step"])), tuple(reader["label"]), tuple(reader["moves"]))


def check_record(code, record):
    joint = read_joint(record["reader"])
    raw = Moore(0, joint.step, tuple(v if v is not None else -1 for v in joint.label))
    require(normalize(observation(code), raw) == joint and joint.states <= max(BANDS),
            "unminimized, mislabeled or oversized reader")
    witnesses = tuple(map(tuple, record["witnesses"]))
    # A second pass via backwards emptiness, with a direct integer witness on
    # every submitted edge. No need to trust a forward search for completeness.
    pairs, cuts = certify(code, joint, witnesses, limit=CUTS)
    require(cuts == tuple(map(tuple, record["cuts"])), "cut table changed")
    edges = tuple((i, j) for i, j, _ in witnesses)
    proof = Score(Fraction(record["rate"]), Fraction(record["K"]),
                  tuple(record["potential"]), tuple(record["cycle"]))
    verify(joint.moves, edges, proof)
    require(signature(joint.moves, edges) == (record["A"], record["missing"]),
            "short-language score changed")
    return joint, edges, proof, pairs, cuts


def shortest(excluder, others, limit=100_000):
    """Shortest word lost by one graph, surviving in ALL others. G precedes S."""
    graphs = [excluder, *others]
    start = tuple(frozenset(range(len(moves))) for moves, edges in graphs)
    seen = {start}
    todo = deque([(start, ())])
    while todo:
        state, prefix = todo.popleft()
        for symbol in (1, -2):
            dest = tuple(frozenset(j for i, j in edges if i in vertices and moves[i] == symbol)
                         for vertices, (moves, edges) in zip(state, graphs))
            if not all(dest[1:]) or dest in seen:
                continue
            if len(seen) >= limit:
                return dict(status="unresolved", tuples=len(seen))
            seen.add(dest)
            word = prefix + (symbol,)
            if not dest[0]:
                require(not admits(*excluder, word) and all(admits(*g, word) for g in others),
                        "independent propagation disagrees")
                return dict(status="witness", tuples=len(seen), word=word)
            todo.append((dest, word))
    return dict(status="absent", tuples=len(seen))


class Comparison:
    def __init__(self, root, check_time):
        self.root, self.check_time = root, check_time
        self.manifest = json.loads((root / "manifest.json").read_text())
        self.code = self.manifest["code"]
        self.graphs, self.records, self.winners, self.results = {}, {}, {}, {}
        self.words, self.lineage = defaultdict(set), {}
        self.ranks, self.checks = {}, {}
        self.controls = {band: set() for band in BANDS}
        self.report = dict(code=self.code, runs={}, comparisons=[], complete=False)
        self.complete = True

    def check_run(self, run, arm, seed):
        name = f"{arm}-{seed}"
        require(name == run["name"], "wrong run")
        data = gzip.decompress((self.root / (name+".json.gz")).read_bytes())
        require(hashlib.sha256(data).hexdigest() == run["sha256"], "run digest mismatch")
        obj = json.loads(data)
        require((obj["code"], obj["seed"], obj["arm"], obj["winners"]) ==
                (self.code, seed, arm, run["winners"]), "misidentified run or changed winner")
        log = obj["attempts"]
        require([r["attempt"] for r in log] == list(range(1, len(log)+1)), "missing attempt")
        if obj["stop"] == "cpu":
            self.complete = False
        elif obj["stop"] == "attempts":
            require(len(log) == obj["budget"], "truncated run")
        else:
            require((arm == "uniform" and obj["stop"] in ("uniform-memory", "uniform-duplicate"))
                    or (arm == "directed" and obj["stop"] == "exhausted"),
                    "unsupported early exit")
        admitted = {r["id"]: r for r in log if r["status"] == "admitted"}
        require(list(admitted) == [r["id"] for r in obj["archive"]], "admission mismatch")
        history, joins = {}, []
        for r in obj["archive"]:
            self.check_time()
            uid = r["id"]
            require(digest(r["reader"]) == uid, "changed reader")
            if uid not in self.graphs:
                joint, edges, proof, pairs, cuts = check_record(self.code, r)
                self.graphs[uid] = joint.moves, edges
                self.ranks[uid] = rank(r)
                self.checks[uid] = digest(r)
                self.records[uid] = joint
            else:
                require(self.checks[uid] == digest(r), "inconsistent duplicate data")
                joint = self.records[uid]
            attempt = admitted[uid]
            parents = attempt["parents"]
            for parent, (x, y) in zip(parents, attempt["distinctions"], strict=True):
                left = self.records[parent]
                require((left.vertex(x) == left.vertex(y)) != (joint.vertex(x) == joint.vertex(y)),
                        "bad distinguishing pair")
            history[uid] = max([joint.states] + [history[p] for p in parents])
            if attempt["kind"] == "join":
                joins.append(dict(child=uid, parents=parents, attempt=attempt["attempt"],
                                  beats_both_rates=self.ranks[uid][0] < min(
                                      self.ranks[p][0] for p in parents)))
            if arm != "evolution":
                for band in BANDS:
                    if joint.states <= band:
                        self.controls[band].add(uid)
        require(self.records[next(iter(admitted))].states == obj["fixed"], "fixed cost mismatch")
        report = dict(stop=obj["stop"], attempts=len(log), distinct=len(admitted),
                      outcomes=dict(Counter(row["status"] for row in log)),
                      peak=max(row.get("peak", 0) for row in log), joins=joins, champions={})
        self.report["runs"][name] = report
        for cap in BANDS:
            key = f"{name}-{cap}"
            winner = min((k for k in admitted if self.records[k].states <= cap),
                         key=self.ranks.__getitem__)
            require(winner == obj["winners"][str(cap)], "winner changed")
            self.winners[key] = winner
            if winner not in self.results:
                rec = next(x for x in obj["archive"] if x["id"] == winner)
                joint, edges, proof, pairs, cuts = check_record(self.code, rec)
                graph = product(self.code, joint)
                require(graph.witnesses == tuple(map(tuple, rec["witnesses"]))
                        and len(graph.step) == rec["forward"], "regeneration discrepancy")
                self.results[winner] = SimpleNamespace(graph=graph, proof=proof, pairs=pairs, cuts=cuts)
            final = self.results[winner]
            rho, k, a, n, rows, _ = self.ranks[winner]
            report["champions"][cap] = dict(id=winner, rate=str(rho), K=str(k), A=a,
                total=n, fixed=obj["fixed"], additional=n-obj["fixed"], rows=rows,
                forward=len(final.graph.step), vertices=len(final.graph.joint.moves),
                edges=len(final.graph.edges), largest_ancestor=history[winner],
                attempt=admitted[winner]["attempt"])
            self.lineage[key] = admitted[winner]

    def compare(self, cap, seed):
        self.check_time()
        key = f"evolution-{seed}-{cap}"
        uid = self.winners[key]
        direct = [self.winners[f"{arm}-0-{cap}"] for arm in DIRECT]
        best = min(direct, key=self.ranks.__getitem__)
        others = sorted({self.winners[f"{arm}-{s}-{cap}"] for arm, s in RUNS if arm != "evolution"})
        forward = shortest(self.graphs[uid], [self.graphs[k] for k in others])
        reverse = shortest(self.graphs[best], [self.graphs[uid]])
        if "unresolved" in (forward["status"], reverse["status"]):
            self.complete = False
        if "word" in forward:
            word = forward["word"]
            # All edge witnesses, including those of losing controls, have
            # already passed the integer checker. Do not try a different word.
            shared = [k for k in sorted(self.controls[cap]) if not admits(*self.graphs[k], word)]
            forward.update(shared=len(shared), first_shared=next(iter(shared), None))
            forward["parents_allow"] = [admits(*self.graphs[p], word)
                                        for p in self.lineage[key]["parents"]]
            self.words[uid].add(word)
        if "word" in reverse:
            self.words[best].add(reverse["word"])
        pairs = {}
        for arm in ("random", "neutral"):
            peer = self.winners[f"{arm}-{seed}-{cap}"]
            pairs[arm] = str(self.ranks[peer][0])
        self.report["comparisons"].append(dict(key=key, band=cap,
            rate=str(self.ranks[uid][0]), direct_rates=[str(self.ranks[k][0]) for k in direct],
            paired=pairs, forward=forward, reverse=reverse, best_direct=best,
            archived_controls=len(self.controls[cap])))

    def audit(self):
        runs = self.manifest["runs"]
        require(len(runs) == len(RUNS), "incomplete set of runs")
        for run, (arm, seed) in zip(runs, RUNS):
            self.check_run(run, arm, seed)
        self.report.update(unique_graphs=len(self.graphs), unique_winners=len(self.results))
        for cap in BANDS:
            for seed in range(8):
                self.compare(cap, seed)
        return {key: (self.results[uid], self.words[uid]) for key, uid in self.winners.items()}


def main(root, output, control=False):
    start, wall = _cpu(), time.monotonic()
    output.mkdir()
    limit = 1800

    def remaining():
        seconds = limit - (_cpu()-start)
        if seconds <= 1:
            raise TimeoutError("independent verification limit")
        return seconds

    c = Comparison(root, remaining)
    if c.code == 1494:
        require(not control and digest(freeze()) == c.manifest["freeze"] ==
                digest(json.loads(FROZEN.read_text())), "freeze mismatch")
    else:
        require(control and c.code == 21566, "unknown rehearsal")
    limit -= c.manifest["prefix_cpu"]
    try:
        finalists = c.audit()
        c.report["audit_cpu"] = _cpu()-start
        c.report["audit_elapsed"] = time.monotonic()-wall
        save_json(output / "comparison.json", c.report)
        print(f"Replaying {len(c.results)} distinct finalists.", flush=True)
        lean = prove(c.code, finalists, output, remaining()-1)
        save_json(output / "replay.json", lean)
        c.report["verification_cpu"] = c.manifest["prefix_cpu"] + _cpu()-start
        c.report["complete"] = (c.complete and lean["complete"] and
                                c.report["verification_cpu"] <= 1800)
        for item in c.report["comparisons"]:
            result = item["forward"]
            item["eligible_for_review"] = eligible(Fraction(item["rate"]),
                list(map(Fraction, item["direct_rates"])), complete=c.report["complete"],
                witness_verified=result["status"] == "witness" and lean["complete"],
                archive_clear=result.get("shared") == 0)
    finally:
        c.report["elapsed"] = time.monotonic()-wall
        save_json(output / "comparison.json", c.report)
    if not c.report["complete"]:
        raise RuntimeError("incomplete comparison, no further decision")
    print("All comparisons and proofs complete.")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), control=sys.argv[3:] == ["--control"])
