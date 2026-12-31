"""One local, time-bounded D2.22b comparison. Never invoked by archive replay."""
from concurrent.futures import ProcessPoolExecutor
from itertools import count
import platform
from random import Random
import subprocess
from time import monotonic

from . import d222bsplit as sp, rank_search, scanner

METHODS = ("guided", "random", "ordered", "suffix")
SECONDS = 20


def _levels(method, root, samples, example, deadline):
    """Each yield accepts the tested readers' obstruction maps in return."""
    if method == "ordered":
        for n in range(1, sp.CAP+1):
            yield rank_search.shapes(n)
        return
    if method == "suffix":
        for k in count(1):
            product = sp.suffix(root, k)
            if len(product) > 2*sp.CAP:
                return
            yield [product]
    if method not in ("guided", "random"):
        raise ValueError("unknown splitting method")
    rng = Random(sp.SEED)
    level = [root]
    while level:
        tested = yield level
        if len(level[0]) == 2*sp.CAP:
            return
        candidates = {}
        for parent, obs in tested:
            for child, projection in sp.children(parent, rng):
                if monotonic() >= deadline:
                    raise TimeoutError
                merit = sp.score(child, samples, obs) if method == "guided" else ()
                # Where several parents reach the same reader keep its best route.
                key = merit, rng.random()
                if child not in candidates or candidates[child][0] < key:
                    candidates[child] = key, parent, projection, obs
        level = sorted(candidates, key=lambda c: candidates[c][0], reverse=True)[:sp.BEAM]
        if method == "guided":
            for child in level:
                _, parent, projection, obs = candidates[child]
                for gap, weights in obs.items():
                    # Prefer an illustrative non-singleton obstruction broken
                    # by a selected edge. This never affects the search order.
                    broken = min(sp.weighted(child, samples[gap], weights)) < 0
                    quality = (broken, len(weights) > 1)
                    if not example or quality > example[0]:
                        example[:] = [quality, dict(before=list(parent), after=list(child),
                                                   projection=list(projection), gap=gap,
                                                   weights=weights)]


def arm(rows, method, budget):
    """Charge proposal and exact verification time. Discard late answers."""
    start = monotonic()
    deadline = start + budget
    table = scanner.table(rows)
    root = sp.canonical(tuple(q for q, _ in table))[0]
    samples = {g: {x: scanner.orbit(table, x, g)[-1] for x in range(64)} for g in (1, 2)}
    example = []
    levels = _levels(method, root, samples, example, deadline)
    result = dict(method=method, attempts=0, largest=0, status="timeout", price=None, levels=[])
    try:
        level = next(levels)
        while True:
            tested = []
            stats = None
            for shape in level:
                if monotonic() >= deadline:
                    raise TimeoutError
                if stats is None:
                    stats = dict(states=len(shape)//2, attempts=0, single=0, joint=0,
                                 infeasible=0, unresolved=0, passed=0)
                    result["levels"].append(stats)
                    result["largest"] = stats["states"]
                obs = {}
                for gap, sample in samples.items():
                    weights = sp.witness(shape, list(sample.items()))
                    price = None
                    if weights:
                        obs[gap] = weights
                        outcome = "single" if len(weights) == 1 else "joint"
                    else:
                        try:
                            price = sp.fit(table, shape, gap, deadline)
                            outcome = "infeasible" if price is None else "passed"
                        except (TimeoutError, OverflowError):
                            outcome = "unresolved"
                    if monotonic() >= deadline:
                        raise TimeoutError
                    stats[outcome] += 1
                    if price:
                        break
                result["attempts"] += 1
                stats["attempts"] += 1
                if price:
                    result.update(status="proved", price=price)
                    break
                if method in ("random", "guided"):
                    tested.append((shape, obs))
            if result["price"]:
                break
            level = levels.send(tested)
    except StopIteration:
        if monotonic() < deadline:
            result["status"] = "exhausted"
    except TimeoutError:
        pass
    result["elapsed"] = round(monotonic()-start, 6)
    return result, example[1] if example else None


def exclusive(runs):
    return [r["method"] for r in runs if r["price"]] == ["guided"]


def _case(job):
    offset, task = job
    rows = task["rows"]
    order = METHODS[offset:] + METHODS[:offset]
    results = {method: arm(rows, method, SECONDS) for method in order}
    runs = [results[m][0] for m in METHODS]
    extra = [arm(rows, m, 10*SECONDS)[0] for m in METHODS[1:]] if exclusive(runs) else []
    return dict(code=task["code"], family=task["family"], rows=rows, runs=runs,
                extensions=extra, example=results["guided"][1])


def experiment():
    jobs = [(i % len(METHODS), task) for i, task in enumerate(sp.tasks())]
    version = subprocess.check_output(["z3", "--version"], text=True).strip()
    with ProcessPoolExecutor(max_workers=6) as pool:
        cases = list(pool.map(_case, jobs))
    return dict(seconds=SECONDS, python=platform.python_version(), z3=version, cases=cases)
