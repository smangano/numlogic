"""D2.6. Freeze a learned vocabulary before comparing it on held-out machines."""
from concurrent.futures import ThreadPoolExecutor

from . import d2journal, d24lang as lang, d25bgen, d25bmin, d25c, d26base, d26gen, d26rules

TRAIN = "oel.d26.train.v1"
TEST = "oel.d26.test.v1"
LIMIT = 32  # preservation questions, each requires one or two solver processes
MARGIN = 10


def _same(expected, observed, label):
    if d2journal.encode(expected) != d2journal.encode(observed):
        raise ValueError(f"D2.6 {label} differs from reconstruction")


def _panel(split, progress):
    cases = d26gen.generate(split, d26base.obstruction, progress)
    for c in cases:
        d26base.verify(c["task"], c["base"])
        lang.validate_candidate(c["reference"])
        if not d26rules.sufficient(c["task"], c["reference"]["clauses"][0]):
            raise ValueError("generator invariant failed the rational cone check")
    return cases


def train(*, workers=1, progress=None, replay=True):
    cases = _panel("A", progress)
    library = d26rules.learn([c["task"] for c in cases])
    result = dict(format=TRAIN, cases=cases, library=library,
                  summary=dict(machines=len(cases), recipes=len(d26rules.RECIPES),
                               slots=d26rules.SLOTS, max_rules=d26rules.MAX_RULES,
                               covered=library[-1]["covered"] if library else 0))
    if replay:
        d25bgen.prove(d25bgen.references(result), workers, progress)
    return result


class _Limit(Exception):
    pass


class _Checks(d25c._Checks):
    def failure(self, clauses):
        if len(self.log) >= LIMIT:
            raise _Limit
        return super().failure(clauses)


def _visible(task):
    """Cheap, sound pruning. Any inductive subset contains all 31 visits in its model."""
    points = d25bmin._prefixes(task, lang.ZERO)
    live = [a for a in d25c.atoms(False) if all(d25c._atom(a, p) for p in points)]
    bad = [row[:3]+[0] for row in d25bmin.bad_states(task)
           if all(d25c._atom(a, row[:3]+[0]) for a in live)]
    return live, bad


def _try(task, visible, bad, added, previous, recheck):
    if previous is not None and (type(previous) is not dict or type(previous.get("log")) is not list):
        raise ValueError("missing preservation ledger")
    checks = _Checks(task, d25c.VISIBLE, None if previous is None else previous["log"], recheck)
    extra = [tuple(item["atom"]) for item in added]
    witness = next((p for p in bad if all(d25c._atom(a, p) for a in extra)), None)
    closed, winner, status = False, None, "excluded"
    if witness is None:
        try:
            live, _ = d25c._close(task, d25c.VISIBLE, checks, pool=visible+extra)
            if live:
                closed, status = True, "inconclusive"
                for limit in range(1, lang.MAX_CLAUSES+1):
                    winner, _ = d25c._reduce(task, d25c.VISIBLE, live, limit, checks)
                    if winner:
                        lang.validate_candidate(winner)
                        status = "proved"
                        break
        except _Limit:
            status = "inconclusive"
    result = dict(added=added, status=status, winner=winner, log=checks.log,
                  calls=len(checks.log), closed=closed, witness=witness)
    if previous is not None:
        _same(result, previous, "preservation ledger")
    return result


def compare(task, library, saved=None, recheck=False):
    """Only the public task and the frozen rules enter this search."""
    lang.validate_task(task)
    if saved is not None and (type(saved) is not dict or set(saved) != set(d26rules.POLICIES)
                              or any(type(v) is not dict for v in saved.values())):
        raise ValueError("missing policy result")
    visible, bad = _visible(task)
    if d25c.GOAL not in visible:
        raise ValueError("goal already failed on a short prefix")
    return {m: _try(task, visible, bad, d26rules.propose(task, m, library),
                    saved[m] if saved is not None else None, recheck)
            for m in d26rules.POLICIES}


def summary(cases):
    policies = d26rules.POLICIES
    rows = {p: [c["results"][p] for c in cases] for p in policies}
    wins = {p: {i for i, r in enumerate(rs) if r["status"] == "proved"} for p, rs in rows.items()}
    solved = {p: len(indices) for p, indices in wins.items()}
    matched = {p: dict(gain=len(wins["learned"]-wins[p]), loss=len(wins[p]-wins["learned"]),
                       net=solved["learned"]-solved[p]) for p in policies[1:]}
    return dict(machines=len(cases), slots=d26rules.SLOTS, limit=LIMIT, margin=MARGIN,
                solved=solved, paired=matched, baseline=0,
                closed={p: sum(r["closed"] for r in rs) for p, rs in rows.items()},
                inconclusive={p: sum(r["status"] == "inconclusive" for r in rs)
                              for p, rs in rows.items()},
                calls={p: sum(r["calls"] for r in rs) for p, rs in rows.items()},
                processes={p: sum(1+(q is not None) for r in rs for q in r["log"])
                           for p, rs in rows.items()},
                unique=sorted(cases[i]["task"]["name"] for i in
                              wins["learned"].difference(*(wins[p] for p in policies[1:]))),
                original_gate=all(matched[p]["net"] >= MARGIN for p in ("random", "ordered")),
                advance=all(m["net"] >= MARGIN for m in matched.values()))


def proofs(cases):
    for c in cases:
        for row in c["results"].values():
            if row["winner"] is not None:
                yield c["task"], dict(candidate=row["winner"])


def evaluate(frozen, *, workers=1, progress=None, saved=None, recheck=False, replay=True):
    if type(workers) is not int or not 1 <= workers <= 4:
        raise ValueError("expected one to four workers")
    if saved is None and not replay:
        raise ValueError("a fresh comparison requires Lean replay")
    expected = train(progress=progress, workers=workers, replay=False)
    _same(expected, frozen, "training panel or frozen library")
    cases = _panel("B", progress)
    if {r["family"] for r in expected["cases"]} & {r["family"] for r in cases}:
        raise ValueError("training and test families overlap")
    previous = [None]*len(cases)
    if saved is not None:
        if (type(saved) is not dict or type(saved.get("cases")) is not list
                or len(saved["cases"]) != len(cases)
                or any(type(c) is not dict or type(c.get("results")) is not dict
                       for c in saved["cases"])):
            raise ValueError("malformed comparison ledger")
        previous = [c["results"] for c in saved["cases"]]
    if replay:
        d25bgen.prove(d25bgen.references(dict(cases=cases)), workers, progress)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        results = pool.map(compare, [c["task"] for c in cases], [expected["library"]]*len(cases),
                           previous, [recheck]*len(cases))
        for i, (c, row) in enumerate(zip(cases, results), 1):
            c["results"] = row
            if progress and i % 20 == 0:
                progress("compared", i, len(cases))
    report = dict(format=TEST, train_id=d2journal.digest(expected), cases=cases, summary=summary(cases))
    if saved is not None:
        _same(report, saved, "test report")
    if replay:
        d25bgen.prove(list(proofs(cases)), workers, progress)
    return report
