"""D2.3 fixed-stream calibration. Only explicit finite words may cross expressions."""
from itertools import product
from time import monotonic_ns

from . import d2journal, d2lang, d2lean, d2proof

FORMAT = "oel.d2.counterexamples.v1"
METHODS = ["none", "same", "shared", "fixed", "producer"]


def _fold(name, spec):
    seed, a, off, on = spec
    update = ["add", ["mul", ["int", a], ["var", "u"]],
              ["if", ["var", "b"], ["int", on], ["int", off]]]
    fn = dict(name=name, params=[["u", "int"], ["b", "bool"]], body=update)
    return fn, ["fold", ["input"], ["int", seed], name]


def stream(plan, *, only=None):
    """Reject unrecognized domains and plans before generating any proposals."""
    if (type(plan) is not dict or set(plan) != {"format", "domain", "slopes", "left_digits",
            "right_seeds", "relations", "order_seed", "fixed", "methods"}
            or plan["format"] != "oel.d2.counterexample-plan.v1"
            or plan["domain"] != "all-finite-boolean-words"
            or plan["methods"] != METHODS or plan["relations"] != ["eq", "le", "lt"]
            or type(plan["order_seed"]) is not int or not 0 <= plan["order_seed"] < 2**64
            or d2journal.encode(plan["fixed"]) != "[[],[false],[true]]"):
        raise ValueError("expected a D2 counterexample plan over all finite words")
    for key, allowed in (("slopes", (1, 2)), ("left_digits", (0, 1)), ("right_seeds", range(1, 7))):
        xs = plan[key]
        if (type(xs) is not list or not xs or any(type(x) is not int or x not in allowed for x in xs)
                or len(set(xs)) != len(xs)):
            raise ValueError("invalid or duplicate " + key)
    if only is not None and only not in plan["relations"]:
        raise ValueError("expected a comparison from the grammar")
    # Rank the slots first. The isolation experiment can retain the original
    # proposal numbers without ever constructing the other claims.
    grid = product(plan["slopes"], plan["left_digits"], plan["right_seeds"])
    slots = [(pair, spec, op) for pair, spec in enumerate(grid, 1) for op in plan["relations"]]
    slots.sort(key=lambda s: d2journal.digest([plan["order_seed"], s[0], s[2]]))
    proposals = []
    for i, (pair, (a, digit, k), op) in enumerate(slots, 1):
        if only is not None and op != only:
            continue
        left, right = [0, a, 1-digit, digit], [k, a, digit, 1-digit]
        f, x = _fold("left", left)
        g, y = _fold("right", right)
        claim = {"law": {"defs": [f, g], "body": [op, x, y]}}
        d2proof.validate_claim(claim)
        proposals.append(dict(pair=pair, left=left, right=right, op=op, claim=claim, seq=i))
    return proposals


def values(claim, word):
    """Re-evaluate the *new* measurements with explicit padding and digit order."""
    law = claim["law"]
    return [d2lang.evaluate({"defs": law["defs"], "body": fold}, list(word))
            for fold in law["body"][1:]]


def screen(proposal, words):
    """Find a local failure. The result is never a proof or a checked refutation."""
    tests = 0
    for word, source in words:
        tests += 1
        try:
            left, right = values(proposal["claim"], word)
        except d2lang.ResourceLimit:
            continue
        if not d2proof.RELATIONS[proposal["op"]](left, right):
            return tests, dict(status="screened", word=list(word), source=source, left=left, right=right)
    return tests, None


def _checked(claim, packet):
    _, (status,) = d2lean.replay([(claim, packet)])
    return status


class _Arm:
    """Each policy owns its pool and can only receive one current claim at a time."""
    def __init__(self, method, plan):
        self.method = method
        self.fixed = [(w, None) for w in plan["fixed"]]
        self.pools = {}
        self.rows = []

    def step(self, p, checker):
        start = monotonic_ns()
        method = self.method
        # A pair number is unique to the exact ordered folds in this validated stream.
        key = p["pair"] if method == "same" else None
        pool = self.pools.setdefault(key, {})
        candidates = self.fixed if method == "fixed" else pool.items()
        tests, hit = screen(p, candidates)
        row = dict(seq=p["seq"], word=None, source=None, left=None, right=None,
                   tests=tests, lean_us=0)
        if hit is not None:
            row.update(hit)
        else:
            claim = p["claim"]
            packet = d2proof.propose(claim)
            if packet["kind"] == "open":
                row.update(status="open", failed=packet["failed"])
            else:
                if packet["kind"] == "word":
                    word = packet["word"]
                    left, right = values(claim, word)
                    if d2proof.RELATIONS[p["op"]](left, right):
                        raise ValueError("producer witness does not falsify the submitted law")
                    row.update(word=word, left=left, right=right)
                if method == "producer" and packet["kind"] == "word":
                    row.update(status="unsubmitted")
                else:
                    t = monotonic_ns()
                    verdict = checker(claim, packet)
                    row["lean_us"] = (monotonic_ns() - t) // 1000
                    if verdict != ("refuted" if packet["kind"] == "word" else "proved"):
                        raise ValueError("unexpected checker verdict")
                    row["status"] = verdict
                    if verdict == "refuted" and method in ("same", "shared"):
                        pool.setdefault(tuple(packet["word"]), p["seq"])
        row["elapsed_us"] = (monotonic_ns() - start) // 1000
        self.rows.append(row)


def summarize(rows, proposals):
    proofs = [r["seq"] for r in rows if r["status"] == "proved"]
    refuted = sum(r["status"] == "refuted" for r in rows)
    first = proofs[0] if proofs else None
    reused = [r for r in rows if r["source"] is not None]
    cross = sum(proposals[r["seq"]-1]["pair"] != proposals[r["source"]-1]["pair"]
                for r in reused)
    return dict(proposals=len(rows), proofs=proofs, refuted=refuted,
                lean_calls=refuted+len(proofs), first_proof=first,
                calls_to_first=(1+sum(r["status"] == "refuted" for r in rows[:first-1])
                                if first else None),
                screened=sum(r["status"] == "screened" for r in rows),
                cross=cross, same=len(reused)-cross,
                **{key: sum(r[key] for r in rows) for key in ("tests", "lean_us", "elapsed_us")})


def _execute(plan, checker, progress=None):
    proposals = stream(plan)
    arms = [_Arm(method, plan) for method in METHODS]
    for i, p in enumerate(proposals):
        shift = i % len(arms)
        for arm in arms[shift:] + arms[:shift]:
            arm.step(p, checker)
        if progress:
            progress(i+1, len(proposals))
    baseline = arms[0].rows
    for arm in arms[1:]:
        for a, b in zip(baseline, arm.rows):
            if ((a["status"] == "proved") != (b["status"] == "proved")
                    or b["status"] in ("screened", "unsubmitted") and a["status"] != "refuted"):
                raise ValueError(f"coverage mismatch in {arm.method} at #{a['seq']}")
    return dict(format=FORMAT, plan_id=d2journal.digest(plan), claims=proposals,
                arms=[dict(method=a.method, rows=a.rows, summary=summarize(a.rows, proposals))
                      for a in arms])


def run(plan, progress=None):
    """No result cache. Time each single-claim submission independently."""
    return _execute(plan, _checked, progress)
