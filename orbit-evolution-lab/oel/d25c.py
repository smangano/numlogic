"""Houdini on D2.5b tables. Keep the unbounded bank separate from the Lean proof."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache

from . import d2journal, d2lean, d24check, d24lang as lang, d24lean, d24search, d25bgen, d25bmin

FORMAT = "oel.d25c.houdini.v1"
GOAL = (-1, -1, 1, 0, 0, 0)   # R-L >= 0. The ordinary D2.4 checker adds this implicitly.
VISIBLE = tuple(lang.ZERO)
HELPERS = (VISIBLE, *d24search.AUX)
CORPUS = "44617c048a8d1aa1d35914b136cc827747be21f003085298f3fbc6ba4984cbda"


@cache
def atoms(helper):
    vectors = d24search.VECTORS if helper else d24search.VISIBLE
    return tuple((guard, *v, m, d) for guard in (-1, 0, 1) for v in vectors
                 for m in (0, 2, 3) for d in (range(m) if m else d24search.BOUNDS))


def _atom(c, p):
    # Separate from lang.holds, which also imposes the goal.
    guard, a, b, h, mod, d = c
    s, l, r, k = p
    if guard != -1 and guard != s:
        return True
    x = a*l + b*r + h*k
    return x % mod == d if mod else x >= d


class _Checks:
    """Replay saved SAT witnesses as actual transitions. Never treat unknown as UNSAT."""

    def __init__(self, task, aux, saved, recheck):
        self.task, self.aux = task, aux
        self.saved = None if saved is None else iter(saved)
        self.recheck = recheck
        self.log = []

    def failure(self, clauses):
        candidate = dict(clauses=clauses, aux=self.aux)
        if self.saved is None:
            # Use only regenerated clauses. Never interpolate data from a ledger.
            query = d24check._preservation_query(self.task, candidate)
            step = d24check._solve(self.task, candidate, query)
            row = None if step is None else step["before"] + [step["bit"]]
        else:
            row = next(self.saved, False)
            if row is None and self.recheck:
                query = d24check._preservation_query(self.task, candidate)
                if d24check._z3(query) != "unsat":
                    raise ValueError("recorded conjunction fails preservation")
        self.log.append(row)
        if row is None:
            return None
        if (type(row) is not list or len(row) != 5 or any(type(i) is not int for i in row)
                or row[0] not in (0, 1) or row[4] not in (0, 1)):
            raise ValueError("invalid or missing transition witness")
        p, bit = row[:4], row[4]
        q = lang.advance(self.task, self.aux, p, bit)
        if not lang.holds(clauses, p) or lang.holds(clauses, q):
            raise ValueError("transition does not refute this conjunction")
        return p, q


def _close(task, aux, checks, *, pool=None):
    """Any inductive subset must omit every atom removed in this loop."""
    start = task["start"] + [0]
    if pool is None:
        pool = atoms(aux != VISIBLE)
    live = [a for a in pool if _atom(a, start)]
    initial = len(live)
    while GOAL in live:
        step = checks.failure([c for c in live if c != GOAL])
        if step is None:
            return live, dict(initial=initial, surviving=len(live), closed=True,
                              steps=checks.log[:-1], live_id=d2journal.digest(live))
        _, q = step
        live = [c for c in live if _atom(c, q)]
    # Once the goal fails we make no assertion about the remaining atoms.
    return [], dict(initial=initial, surviving=0, closed=False, steps=checks.log, live_id=None)


def _reduce(task, aux, live, limit, checks):
    """Find a short inductive subset by branching on necessary exclusions.

    At a failed step p -> q, every inductive extension of the current
    conjunction has to exclude p. Try each remaining atom that does so.
    The finite grid chooses cheap obstructions. Only an all-integer check
    can end the search successfully.
    """
    candidates = sorted((a for a in live if a != GOAL), key=lambda a: (d24search._cost(a), a))
    hs = (0,) if aux == VISIBLE else (-1, 0, 1)
    # Precompute masks on grid transitions. A point from which a short
    # continuation violates the goal must also be excluded by every proof.
    bad = {tuple(r[:3]) for r in d25bmin.bad_states(task)}
    points = [(*p, h) for p in d25bmin._GRID for h in hs]
    successors = [[lang.advance(task, aux, p, b) for b in (0, 1)] for p in points]
    required = sum(1 << i for i, p in enumerate(points) if p[:3] in bad)
    rejects, broken = {}, {}
    for a in candidates:
        rejects[a] = sum(1 << i for i, p in enumerate(points) if not _atom(a, p))
        broken[a] = sum(1 << i for i, (q, r) in enumerate(successors)
                        if not _atom(a, q) or not _atom(a, r))

    seen = set()

    def visit(cs, allowed, missed):
        if cs in seen:
            return None
        seen.add(cs)
        if missed:
            if len(cs) == limit:
                return None
            bit = missed & -missed
            choices = (a for a in candidates if rejects[a] & bit)
        else:
            edge = checks.failure(cs)
            if edge is None:
                return d24search._make(cs, aux)
            if len(cs) == limit:
                return None
            choices = (a for a in candidates if not _atom(a, edge[0]))
        for a in choices:
            keep = allowed & ~rejects[a]
            pending = (missed | broken[a]) & keep
            if pending and len(cs)+1 == limit:
                continue
            hit = visit(tuple(sorted((*cs, a))), keep, pending)
            if hit is not None:
                return hit
        return None

    winner = visit((), (1 << len(points))-1, required)
    return winner, len(seen)


def _bank(task, aux, limit, saved=None, recheck=False):
    steps = tests = None
    if saved is not None:
        if (type(saved) is not dict or type(saved.get("steps")) is not list
                or type(saved.get("tests")) is not list or type(saved.get("closed")) is not bool):
            raise ValueError("missing or malformed Houdini bank")
        steps = saved["steps"] + ([None] if saved["closed"] else [])
        tests = saved["tests"]
    live, bank = _close(task, aux, _Checks(task, aux, steps, recheck))
    reduction = _Checks(task, aux, tests, recheck)
    winner, visited = _reduce(task, aux, live, limit, reduction) if live else (None, 0)
    bank.update(aux=list(aux), tests=reduction.log, visited=visited)
    if saved is not None and d2journal.encode(bank) != d2journal.encode(saved):
        raise ValueError("Houdini bank differs from replay")
    return winner, bank, live


def _alternative(task, live, lower, saved, recheck):
    """Explain a helper's contribution when an all-visible proof also exists.

    These longer proofs are a separate audit. They cannot win a benchmark case.
    """
    tests = None
    if saved is not None:
        alt = saved.get("alternative")
        if type(alt) is not dict or type(alt.get("tests")) is not list:
            raise ValueError("missing alternative proof history")
        tests = alt["tests"]
    checks = _Checks(task, VISIBLE, tests, recheck)
    total = 0
    for k in range(lower+1, 5):
        witness, visited = _reduce(task, VISIBLE, live, k, checks)
        total += visited
        if witness is not None:
            return dict(winner=witness, visited=total, tests=checks.log)
    raise RuntimeError(f"{task['name']}: no short visible audit proof")


def solve(task, saved=None, recheck=False):
    """D2.5b policy input is just the table, never the answer or its size."""
    lang.validate_task(task)
    lower = next((k for k in (3, 2, 1) if d25bmin.certify(task, k)), 0)
    # The D2.5b benchmark requires that the proved lower bound is attained.
    # On other inputs this need not hold. Exhaustion here is inconclusive.
    banks = []
    visible = []
    for i, aux in enumerate(HELPERS):
        record = None
        if saved is not None:
            if (type(saved) is not dict or type(saved.get("banks")) is not list
                    or i >= len(saved["banks"]) or type(saved["banks"][i]) is not dict):
                raise ValueError("missing bank")
            record = saved["banks"][i]
        winner, bank, live = _bank(task, aux, lower, record, recheck)
        if aux == VISIBLE:
            visible = live
        banks.append(bank)
        if winner is not None:
            d25bgen.check_reference(winner, lower)
            alt = _alternative(task, visible, lower, saved, recheck) if i and visible else None
            result = dict(task=task["name"], lower=lower, winner=winner, banks=banks, alternative=alt)
            if saved is not None and d2journal.encode(result) != d2journal.encode(saved):
                raise ValueError("Houdini case differs from replay")
            return result
    raise RuntimeError(f"{task['name']}: no proof at computed lower bound {lower}")


def summary(cases):
    banks = [b for row in cases for b in row["banks"]]
    extras = [row["alternative"] for row in cases if row["alternative"]]
    return dict(machines=len(cases),
                sizes=dict(Counter(str(r["lower"]) for r in cases)),
                visible_closed=sum(r["banks"][0]["closed"] for r in cases),
                visible_short=sum(r["winner"]["aux"] == lang.ZERO for r in cases),
                banks=len(banks), closed=sum(b["closed"] for b in banks),
                eliminations=sum(len(b["steps"]) for b in banks),
                reduction_checks=sum(len(b["tests"]) for b in banks),
                alternatives=dict(Counter(str(len(a["winner"]["clauses"])) for a in extras)),
                alternative_checks=sum(len(a["tests"]) for a in extras),
                visited=sum(b["visited"] for b in banks))


def _build(corpus, workers, saved=None, recheck=False, progress=None):
    if type(workers) is not int or not 1 <= workers <= 4:
        raise ValueError("expected one to four workers")
    if d2journal.digest(corpus) != CORPUS:
        raise ValueError("expected the frozen D2.5b corpus")
    # Pass only the public tables to solve. The key is used after the search.
    tests = [c for c in corpus["cases"] if c["split"] == "test"]
    if saved is None:
        previous = [None]*len(tests)
    else:
        if (type(saved) is not dict or type(saved.get("cases")) is not list
                or len(saved["cases"]) != len(tests)
                or any(type(row) is not dict for row in saved["cases"])):
            raise ValueError("incomplete Houdini results")
        previous = saved["cases"]

    cases = []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = pool.map(solve, [c["task"] for c in tests], previous, [recheck]*len(tests))
        for c, row in zip(tests, rows):
            if c["size"] != row["lower"]:
                raise ValueError("computed lower bound disagrees with D2.5b")
            cases.append(row)
            if progress and len(cases) % 30 == 0:
                progress("machines", len(cases), len(tests))
    result = dict(format=FORMAT, corpus_id=CORPUS, cases=cases, summary=summary(cases))
    if saved is not None and d2journal.encode(result) != d2journal.encode(saved):
        raise ValueError("Houdini report differs from reconstruction")
    return result


def proofs(corpus, report, *, alternatives=False):
    tasks = {c["task"]["name"]: c["task"] for c in corpus["cases"] if c["split"] == "test"}
    if alternatives:
        return [(tasks[r["task"]], {"candidate": r["alternative"]["winner"]})
                for r in report["cases"] if r["alternative"]]
    return [(tasks[r["task"]], {"candidate": r["winner"]}) for r in report["cases"]]


def _validate_visible(candidate):
    """Separate, four-clause limit only for the no-helper audit."""
    if (type(candidate) is not dict or set(candidate) != {"aux", "clauses"}
            or candidate["aux"] != lang.ZERO or type(candidate["clauses"]) is not list
            or not 1 <= len(candidate["clauses"]) <= 4):
        raise ValueError("expected one to four visible clauses")
    for clause in candidate["clauses"]:
        lang.validate_candidate(dict(aux=candidate["aux"], clauses=[clause]))
        if tuple(clause) not in atoms(False):
            raise ValueError("outside visible grammar")


def replay_visible(jobs):
    source, targets, verdicts = d24lean._render(jobs, _validate_visible)
    if verdicts != ["proved"]*len(jobs):
        raise ValueError("expected no-helper proofs")
    d2lean._check_generated(source, targets)
    return source


def _prove(corpus, result, workers, progress):
    n = d25bgen.prove(proofs(corpus, result), workers, progress)
    extra = proofs(corpus, result, alternatives=True)
    for i in range(0, len(extra), 8):
        replay_visible(extra[i:i+8])
    return n, len(extra)


def run(corpus, *, workers=1, progress=None):
    result = _build(corpus, workers, progress=progress)
    _prove(corpus, result, workers, progress)
    return result


def verify(corpus, report, *, workers=1, replay=False, recheck=False, progress=None):
    if type(report) is not dict or report.get("format") != FORMAT:
        raise ValueError("expected a D2.5c report")
    result = _build(corpus, workers, report, recheck, progress)
    n, extra = _prove(corpus, result, workers, progress) if replay else (0, 0)
    return dict(replayed=n, alternatives_replayed=extra, rechecked_z3=recheck, summary=result["summary"])
