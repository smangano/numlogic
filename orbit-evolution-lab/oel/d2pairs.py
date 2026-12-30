"""Matched retrieval controls, before D2.4. No population or training here.

Withhold all prior code in the baseline. In its partner, expose only the
requested helper and its private dependencies. Neither search excludes
rediscoveries or equivalent solutions from the shared fresh grammar.
"""
from copy import deepcopy

from . import d2audit, d2helpers, d2journal, d2lang, d2lean, d2memory, d2proof, d2screen

FORMAT = "oel.d2.pairs.v1"
PLAN = "oel.d2.pair-plan.v1"


def _validate(plan, count):
    if (type(plan) is not dict or plan.get("format") != PLAN or
            set(plan) != {"format", "target", "seeds", "budget", "helpers", "direct"}):
        raise ValueError("expected a D2 pair plan")
    if type(plan["budget"]) is not int or not 1 <= plan["budget"] <= count + 1:
        raise ValueError("budget exceeds the fresh pool plus one retained proposal")
    seeds = plan["seeds"]
    if (type(seeds) is not list or not 1 <= len(seeds) <= 256 or
            any(type(s) is not int or not 0 <= s < 2**64 for s in seeds)
            or len(set(seeds)) != len(seeds)):
        raise ValueError("expected distinct seeds")
    target = plan["target"]
    if type(target) is not dict or set(target) != {"rows", "start"}:
        raise ValueError("the target supplies only scanner rows and start")
    d2proof.validate_table(target["rows"], target["start"])
    if (type(plan["helpers"]) is not list or not 1 <= len(plan["helpers"]) <= 16
            or type(plan["direct"]) is not list or len(plan["direct"]) > 16):
        raise ValueError("expected one to sixteen helpers and up to sixteen direct checks")
    if (any(type(n) is not int for n in plan["direct"])
            or len(set(plan["direct"])) != len(plan["direct"])):
        raise ValueError("direct checks require distinct event numbers")


def _event(snapshot, n):
    if type(n) is not int or not 1 <= n <= len(snapshot["events"]):
        raise ValueError("event outside the frozen history")
    return snapshot["events"][n-1]


def _retained(snapshot, spec):
    if type(spec) is not dict or set(spec) != {"name", "seq"} or type(spec["name"]) is not str:
        raise ValueError("identify a helper by event and name")
    event = _event(snapshot, spec["seq"])
    helper = d2memory._helper(event, spec["name"])
    # Extract just an update. No outer goal, examples, prices or verdicts.
    draft = {"defs": [], "body": ["fold", ["input"], ["int", 0], "update"]}
    program = d2helpers.reuse(event["program"], spec["name"], draft, "update")
    if d2lang.validate(program) != "int":
        raise ValueError("expected an integer update")
    return helper["id"], program


def _direct(event):
    """Reconstruct a word proof after eliminating ordinary calls and unused defs."""
    if event["goal"] != "word" or event["status"] != "proved":
        raise ValueError("direct checks need previously proved word laws")
    program = event["program"]
    d2proof.paired(program)
    names = {fold[3] for fold in program["body"][1:]}
    defs = [dict(fn, body=d2lang.inline(program, fn["name"]))
            for fn in program["defs"] if fn["name"] in names]
    # Inlining preserves nested iteration references, even in a dead branch.
    # Such an update cannot count as a successful helper-free reconstruction.
    if any(d2helpers._rewrite(fn["body"])[1] for fn in defs):
        return None
    law = {"defs": defs, "body": deepcopy(program["body"])}
    claim = {"law": law}
    packet = d2proof.propose(claim)
    if packet["kind"] != "induction":
        return None
    return claim, packet


def order(pool, seed):
    """Use a reproducible permutation, independent of the submitted ordering hints."""
    indices = sorted(range(len(pool)), key=lambda i: d2journal.digest([FORMAT, seed, i]))
    return [pool[i] for i in indices]


def search(target, fresh, budget, retained=None):
    """One proposal slot per update, including retrieval and duplicates.

    Return the first candidate for checking. No candidate earns a score here.
    """
    candidates = fresh if retained is None else [retained, *fresh]
    for n, program in enumerate(candidates[:budget], 1):
        claim = dict(target, program=program)
        potential, failed, _ = d2proof.derive(claim)
        if failed is None:
            packet = dict(format=d2proof.FORMAT, claim=claim, kind="additive", potential=potential)
            via = "retained" if retained is not None and n == 1 else "fresh"
            return dict(first=n, via=via, candidate=d2journal.digest(program)), (claim, packet)
    return dict(first=None, via="none", candidate=None), None


def compare(snapshot, plan):
    """Replay every distinct success. Any checker failure invalidates the comparison."""
    d2audit.verify(snapshot)
    pool = list(d2screen.candidates())
    _validate(plan, len(pool))
    target, seeds, budget = plan["target"], plan["seeds"], plan["budget"]
    inputs = [_retained(snapshot, spec) for spec in plan["helpers"]]
    if len({key for key, _ in inputs}) != len(inputs):
        raise ValueError("duplicate helper identity")
    cases = [dict(spec, id=key, pairs=[]) for spec, (key, _) in zip(plan["helpers"], inputs)]
    checks = {}

    def submit(result):
        arm, request = result
        if request is not None:
            checks[arm["candidate"]] = request
        return arm

    # Start from the same fresh order, even if the retained helper is a duplicate.
    for seed in seeds:
        fresh = order(pool, seed)
        baseline = submit(search(target, fresh, budget))
        for case, (_, program) in zip(cases, inputs):
            alternative = submit(search(target, fresh, budget, program))
            case["pairs"].append(dict(seed=seed, with_memory=alternative, without_memory=baseline))

    direct = []
    for seq in plan["direct"]:
        request = _direct(_event(snapshot, seq))
        if request is not None:
            direct.append(seq)
            checks[d2journal.digest(request[0]["law"])] = request
    # Cache only the final replay. Every paired search is charged in full.
    requests = list(checks.values())
    for i in range(0, len(requests), 16):
        batch = requests[i:i+16]
        _, verdicts = d2lean.replay(batch)
        if verdicts != ["proved"]*len(batch):
            raise RuntimeError("unverified matched result")
    return dict(format=FORMAT, head=snapshot["head"], plan=d2journal.digest(plan),
                target=target, budget=budget, seeds=seeds, cases=cases, direct=direct,
                pool=d2journal.digest(pool), fresh_count=len(pool), checked=list(checks))
