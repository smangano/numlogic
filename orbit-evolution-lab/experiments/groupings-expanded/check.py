"""Post-lock replay of the larger grouping comparison. No native search library."""

from collections import defaultdict
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import monotonic
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1]), str(HERE.parent / "groupings-1494")]

from expanded import ATTEMPTS, BANDS, CAPS, CUTS, FIELDS, LIMIT, RUNS, identity, unpack
from compare import require, shortest
from prove import _cpu, prove
from oel.grouping_graph import admits, score, verify
from oel.grouping_policy import eligible
from oel.grouping_product import certify, product
from oel.grouping_reader import Moore, normalize
from oel.grouping_search import DIRECT, FLAT, encode, observation, signature

ARCHIVES = ("evolution", "structure")
CONTROLS = tuple(f"{arm}-{seed}" for arm, seed in RUNS if arm not in ARCHIVES)


def rebuild(code, joint, data):
    """Only the packed reader is evidence. Recover and check all its graph data."""
    raw = Moore(0, joint.step, tuple(-1 if v is None else v for v in joint.label))
    require(normalize(observation(code), raw, limit=LIMIT) == joint, "noncanonical reader")
    graph = product(code, joint, limit=LIMIT)
    pairs, cuts = certify(code, joint, graph.witnesses, limit=CUTS)
    proof = score(joint.moves, graph.edges)
    verify(joint.moves, graph.edges, proof)
    count, missing = signature(joint.moves, graph.edges)
    require((len(graph.step), len(cuts), len(graph.edges), str(proof.rate),
             str(proof.allowance), count, missing, list(proof.cycle)) ==
            tuple(data[k] for k in ("forward", "cuts", "edges", "rate", "K",
                                    "A", "missing", "cycle")), "changed graph or score")
    return SimpleNamespace(graph=graph, pairs=pairs, cuts=cuts, proof=proof)


def leaders(log):
    """Recompute winners from the recorded ranks. Decode readers for final ties."""
    best = {}
    for at, (_, _, _, status, peak, n, data) in enumerate(log, 1):
        if status != "admitted":
            continue
        require(0 < n <= BANDS[-1] and len(data["table"]) == 8*n and
                max(n, data["forward"]) <= peak <= LIMIT and data["cuts"] <= CUTS,
                f"bad resource counts at attempt {at}")
        if n > max(CAPS):
            continue
        prefix = Fraction(data["rate"]), Fraction(data["K"]), data["A"], n, data["cuts"]
        possible = [cap for cap in CAPS if n <= cap and
                    (cap not in best or prefix <= best[cap][0][:-1])]
        if possible:
            joint = unpack(data)
            key = (*prefix, identity(joint))
            for cap in possible:
                if cap not in best or key < best[cap][0]:
                    best[cap] = key, at, joint, data
    require(set(best) == set(CAPS), "missing cap")
    return best


class Audit:
    def __init__(self, locked):
        self.locked = locked
        raw = (locked / "manifest.json").read_bytes()
        manifest = json.loads(raw)
        self.code = manifest["code"]
        self.base = normalize(observation(self.code), FLAT)
        self.digests = {r["name"]: r["sha256"] for r in manifest["runs"]}
        require(len(manifest["runs"]) == len(RUNS) and
                set(self.digests) == {f"{a}-{s}" for a, s in RUNS}, "wrong run set")
        self.report = dict(code=self.code, manifest_sha256=sha256(raw).hexdigest(),
                           complete=False, champions={}, comparisons=[])
        self.winners, self.ranks, self.results, self.graphs = {}, {}, {}, {}
        self.records, self.searches, self.words = {}, {}, defaultdict(set)

    def read(self, name):
        data = gzip.decompress((self.locked / (name + ".json.gz")).read_bytes())
        require(sha256(data).hexdigest() == self.digests[name], f"{name} digest mismatch")
        return json.loads(data)

    def check_run(self, arm, seed):
        name = f"{arm}-{seed}"
        obj = self.read(name)
        require((obj["code"], obj["arm"], obj["seed"], tuple(obj["fields"])) ==
                (self.code, arm, seed, FIELDS), f"{name} header")
        log, budget, stop = obj["log"], obj["budget"], obj["stop"]
        require(1 <= len(log) <= budget <= ATTEMPTS and
                (budget == ATTEMPTS or self.code != 1494), f"{name} budget")
        require((stop == "attempts" and len(log) == budget)
                or (arm == "uniform" and stop == "uniform-" + log[-1][3] and
                    log[-1][3] in ("memory", "duplicate", "cuts", "intermediate"))
                or (arm == "directed" and stop == "exhausted"), f"{name} stop")
        require(log[0][0] == "base" and log[0][3] == "admitted" and
                obj["fixed"] == self.base.states and unpack(log[0][-1]) == self.base,
                f"{name} fixed cost")
        for cap, (rank, at, joint, data) in leaders(log).items():
            key = f"{name}-{cap}"
            uid = sha256(rank[-1]).hexdigest()
            require(obj["winners"][str(cap)] == dict(at=at, sha256=uid),
                    f"{key} changed winner")
            if uid not in self.results:
                result = rebuild(self.code, joint, data)
                self.results[uid] = result
                self.records[uid] = data
                self.ranks[uid] = rank
                self.graphs[uid] = joint.moves, result.graph.edges
            require(self.records[uid] == data and self.ranks[uid] == rank,
                    f"{key} inconsistent finalist")
            self.winners[key] = uid
            self.report["champions"][key] = dict(
                id=uid, attempt=at, total=joint.states, vertices=len(joint.moves),
                rows=data["cuts"], **{k: data[k] for k in
                    ("rate", "K", "A", "missing", "cycle", "edges", "forward")})

    def search(self, uid, others):
        key = uid, tuple(others)
        if key not in self.searches:
            result = shortest(self.graphs[uid], [self.graphs[k] for k in others],
                              limit=100_000)
            if "word" in result:
                self.words[uid].add(result["word"])
            self.searches[key] = result
        # Archive checks depend on the cap, even for identical finalists.
        return self.searches[key].copy()

    def compare(self, cap):
        controls = sorted({self.winners[f"{name}-{cap}"] for name in CONTROLS})
        direct = [self.winners[f"{a}-0-{cap}"] for a in DIRECT]
        best = min(direct, key=self.ranks.__getitem__)
        for seed in range(8):
            for arm, peer in (ARCHIVES, ARCHIVES[::-1]):
                key, other = f"{arm}-{seed}-{cap}", f"{peer}-{seed}-{cap}"
                uid = self.winners[key]
                self.report["comparisons"].append(dict(
                    key=key, band=cap, rate=str(self.ranks[uid][0]), controls=controls,
                    best_direct=best, direct_rates=[str(self.ranks[k][0]) for k in direct],
                    forward=self.search(uid, controls), reverse=self.search(best, [uid]),
                    peer=other, versus_peer=self.search(uid, [self.winners[other]])))

    def check_archive(self):
        """One pass over distinct affordable readers. A single veto ends that test."""
        pending = defaultdict(list)
        for item in self.report["comparisons"]:
            result = item["forward"]
            if "word" in result:
                pending[item["band"], result["word"]].append(result)
        checked = defaultdict(int)

        def finish(key, veto=None):
            for result in pending.pop(key):
                result.update(archive_clear=veto is None, first_shared=veto,
                              controls_checked=checked[key])

        seen = set()
        for name in CONTROLS:
            if not pending:
                return
            for at, row in enumerate(self.read(name)["log"], 1):
                if not pending:
                    return
                _, _, _, status, _, n, data = row
                if status != "admitted":
                    continue
                needed = [key for key in pending if n <= key[0]]
                if not needed:
                    continue
                joint = unpack(data)
                token = sha256(identity(joint)).digest()
                if token in seen:
                    continue
                seen.add(token)
                graph = product(self.code, joint, limit=LIMIT)
                require(len(graph.edges) == data["edges"] and len(graph.step) == data["forward"],
                        f"{name} attempt {at} graph discrepancy")
                veto = None
                for key in needed:
                    checked[key] += 1
                    if not admits(joint.moves, graph.edges, key[1]):
                        if veto is None:
                            # Check omissions independently before accepting a veto.
                            rebuild(self.code, joint, data)
                            veto = dict(run=name, attempt=at, id=token.hex())
                        finish(key, veto)
        for key in list(pending):
            finish(key)

    def audit(self):
        for arm, seed in RUNS:
            self.check_run(arm, seed)
        self.report["unique_winners"] = len(self.results)
        for cap in CAPS:
            self.compare(cap)
        self.check_archive()
        return {key: (self.results[uid], self.words[uid]) for key, uid in self.winners.items()}


def main(locked, verified):
    start, wall = _cpu(), monotonic()
    verified.mkdir()
    audit = Audit(locked)
    report = audit.report

    def save():
        report["elapsed"] = monotonic() - wall
        (verified / "comparison.json").write_bytes(encode(report) + b"\n")

    try:
        finalists = audit.audit()
        report.update(audit_cpu=_cpu()-start, audit_elapsed=monotonic()-wall)
        save()
        print(f"Replaying {len(audit.results)} distinct finalists", flush=True)
        # Preserve the emitted sources alongside the independent replay evidence.
        lean = prove(audit.code, finalists, verified, 1800)
        (verified / "replay.json").write_bytes(encode(lean) + b"\n")
        resolved = all(item[k]["status"] in ("absent", "witness")
                       for item in report["comparisons"]
                       for k in ("forward", "reverse", "versus_peer"))
        complete = resolved and lean["complete"]
        for item in report["comparisons"]:
            forward = item["forward"]
            item["eligible_for_review"] = eligible(
                Fraction(item["rate"]), list(map(Fraction, item["direct_rates"])),
                complete=complete, witness_verified=lean["complete"] and "word" in forward,
                archive_clear=forward.get("archive_clear", False))
        report.update(complete=complete, verification_cpu=_cpu()-start)
        require(complete, lean.get("error", "unresolved language comparison"))
    except Exception as error:
        report.update(complete=False, error=str(error))
        raise
    finally:
        save()
    print(f"Verified {len(finalists)} champion slots and "
          f"{len(report['comparisons'])} comparisons.", flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
