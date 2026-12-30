"""Train on generated machines, then compare frozen policies on disjoint tables."""
from collections import defaultdict

from . import d2journal, d24check, d25, d25bgen, d25labels, d25model

FORMAT = "oel.d25b.learning.v1"
LABELS = ("winners", "retained", "shuffled")


def encode(data):
    """One case or trial per line. Full histories are reconstructed by digest."""
    lines = []
    for key, value in data.items():
        if key in ("cases", "training", "runs"):
            block = "[\n    " + ",\n    ".join(map(d2journal.encode, value)) + "\n  ]"
        else:
            block = d2journal.encode(value)
        lines.append(f'  "{key}": {block}')
    return "{\n" + ",\n".join(lines) + "\n}\n"


def _same(expected, observed, what):
    if d2journal.encode(expected) != d2journal.encode(observed):
        raise ValueError(f"D2.5b {what} differs from reconstruction")


def _seed(plan, task, replica):
    return int(d2journal.digest(["D25b", plan["seed"], task["name"], replica])[:12], 16)


def _oracle(item):
    """The only external answers needed to regenerate a complete history."""
    if type(item) is not dict or type(item.get("solver")) is not list:
        raise ValueError("expected solver ledger")
    answers = iter(item["solver"])

    def answer(task, candidate):
        entry = next(answers, None)
        if type(entry) is not list or len(entry) != 2:
            raise ValueError("missing solver answer")
        # assess() checks each concrete violation. A null answer is provisional.
        return entry[1]
    return answer


def _trial(task, plan, model, method, replica, saved):
    seed = _seed(plan, task, replica)
    oracle = d24check.solver_step if saved is None else _oracle(saved)
    r = d25._trial(task, model, method, seed, plan["budget"], oracle)
    item = dict(task=task["name"], method=method, seed=seed, replica=replica,
                first=r["first"], winner=r["winner"], digest=d2journal.digest(r),
                solver=[[x["i"], x["step"]] for x in r["log"] if x["stage"] == "solver"],
                votes=len(r["votes"]), overrides=sum(v[3] != v[4] for v in r["votes"]))
    if saved is not None:
        _same(item, saved, "trial")
    return r, item


def _submit(jobs, task, candidate):
    jobs[task["name"], d2journal.encode(candidate)] = (task, dict(candidate=candidate))


def _deletions(task, winner, saved, jobs):
    """Retest just the single deletions used by D2.5. Prove any survivors."""
    cs, tests = winner["clauses"], []
    if saved is not None and (type(saved) is not list or len(saved) != len(cs)):
        raise ValueError("missing deletion responses")
    for i in range(len(cs)):
        keep = [j+1 for j in range(len(cs)) if j != i]
        reduced = dict(winner, clauses=cs[:i]+cs[i+1:])
        oracle = d24check.solver_step if saved is None else lambda t, p: saved[i]
        result = d24check.assess(task, reduced, oracle)
        if result["status"] == "proved":
            _submit(jobs, task, reduced)
        tests.append(dict(keep=keep, status=result["status"], step=result["step"]))
    return tests


def _training_examples(task, trials, saved, jobs):
    """Process one training machine at a time, never a reference solution."""
    source = dict(plan=dict(tasks=[task]), runs=trials)
    groups, audit = {}, []
    if saved is not None and type(saved) is not list:
        raise ValueError("expected a list of deletion records")
    for r in trials:
        w = r["winner"]
        if w is None:
            continue
        key = d2journal.encode(w)
        if key not in groups:
            if saved is not None and (len(saved) <= len(audit) or
                                      type(saved[len(audit)]) is not list):
                raise ValueError("incomplete winning evidence")
            answers = None if saved is None else saved[len(audit)]
            subsets = _deletions(task, w, answers, jobs)
            audit.append([s["step"] for s in subsets])
            groups[key] = dict(task=task["name"], candidate=w, subsets=subsets, uses=[])
        groups[key]["uses"].append([r["method"], r["seed"], r["first"]])
    if saved is not None:
        _same(audit, saved, "deletion responses")
    history = dict(format="oel.d24.deletions.v1", report_id=d2journal.digest(source),
                   groups=list(groups.values()))
    rows, edges = d25labels.extract(source, history, [])
    return rows, edges, audit


class Counts:
    """Sufficient statistics for the original learner, aggregated across tasks."""
    def __init__(self):
        self.n = defaultdict(int)
        self.total = defaultdict(lambda: [0]*len(d25model.FEATURES))

    def add(self, rows):
        labels = d25model._labels(rows)
        for i, r in enumerate(rows):
            vector = d25model.features(r["candidate"])
            for key in ("all", *LABELS):
                if key == "all" or i in labels[key]:
                    self.n[key] += 1
                    for j, x in enumerate(vector):
                        self.total[key][j] += x

    def model(self):
        weights = {}
        for key in LABELS:
            p, n = self.n[key], self.n["all"]-self.n[key]
            weights[key] = [d25model._per_mille(h*n-(t-h)*p, p*n) if p and n else 0
                            for h, t in zip(self.total[key], self.total["all"])]
        return dict(examples=self.n["all"], winners=self.n["winners"],
                    retained=self.n["retained"]-self.n["winners"], weights=weights,
                    totals=dict(self.total))


def _saved(saved, key, length):
    if saved is None:
        return [None]*length
    data = saved.get(key)
    if type(data) is not list or len(data) != length or any(type(x) is not dict for x in data):
        raise ValueError(f"missing or malformed {key} ledger")
    return data


def _train(plan, tasks, saved, progress):
    """Only real search results from the training tables provide labels."""
    reps = plan["training_replicas"]
    previous = _saved(saved, "training", len(tasks)*reps)
    records, jobs, counts, audit, credits = [], {}, Counts(), {}, []
    answers = None if saved is None else saved.get("deletions")
    if saved is not None and type(answers) is not dict:
        raise ValueError("missing D2.5b deletions")
    for i, task in enumerate(tasks, 1):
        runs = []
        for j in range(1, reps+1):
            r, item = _trial(task, plan, None, "guided", j, previous[len(records)])
            records.append(item)
            runs.append(r)
            if r["winner"] is not None:
                _submit(jobs, task, r["winner"])
        name = task["name"]
        old = None if answers is None else answers.get(name, [])
        if answers is not None and type(old) is not list:
            raise ValueError("expected a list of recorded deletions")
        rows, edges, tests = _training_examples(task, runs, old, jobs)
        if tests:
            audit[name] = tests
        credits.extend(edges)
        counts.add(rows)
        if progress and i % 200 == 0:
            progress("training machines", i, len(tasks))
    model = counts.model()
    if saved is not None:
        _same(model, saved.get("model"), "training model")
    return dict(training=records, model=model, credits=credits, deletions=audit), jobs


def _evaluate(plan, tasks, model, saved, progress):
    reps = plan["test_replicas"]
    previous = _saved(saved, "runs", len(tasks)*reps*len(d25.METHODS))
    records, jobs = [], {}
    for i, task in enumerate(tasks, 1):
        for j in range(1, reps+1):
            for method in d25.METHODS:
                r, item = _trial(task, plan, model, method, j, previous[len(records)])
                records.append(item)
                if r["winner"] is not None:
                    _submit(jobs, task, r["winner"])
        if progress and i % 40 == 0:
            progress("evaluation machines", i, len(tasks))
    return records, jobs


def summary(rows, budget):
    methods = {m: [r for r in rows if r["method"] == m] for m in d25.METHODS}
    wins = {m: {(r["task"], r["replica"]) for r in trials if r["first"] is not None}
            for m, trials in methods.items()}
    return {m: dict(runs=len(trials), wins=len(wins[m]), tasks=len({t for t, _ in wins[m]}),
                    guided_only=len(wins["guided"]-wins[m]),
                    method_only=len(wins[m]-wins["guided"]),
                    proposals=sum(r["first"] or budget for r in trials),
                    early=sum(r["first"] is not None and r["first"] < 12 for r in trials))
            for m, trials in methods.items()}


def _tasks(corpus, split):
    return [c["task"] for c in corpus["cases"] if c["split"] == split]


def _build(corpus, workers, replay, saved=None, progress=None, freeze=None):
    """Corpus is already validated. Neither search phase gets the answer key."""
    plan = corpus["plan"]
    train, jobs = _train(plan, _tasks(corpus, "train"), saved, progress)
    if replay:
        d25bgen.prove(list(jobs.values()), workers, progress)
    training_id = d2journal.digest(train)
    if freeze:
        freeze(train)
    rows, tests = _evaluate(plan, _tasks(corpus, "test"), train["model"], saved, progress)
    if d2journal.digest(train) != training_id:
        raise RuntimeError("training history or weights changed during evaluation")
    if replay:
        d25bgen.prove(list(tests.values()), workers, progress)
    sizes = {c["task"]["name"]: c["size"] for c in corpus["cases"]}
    for r in train["training"] + rows:
        if r["winner"] is not None:
            count = len(r["winner"]["clauses"])
            d25bgen.check_reference(r["winner"], count)
            if count < sizes[r["task"]]:
                raise RuntimeError("winner contradicts the finite lower certificate")
    strata = {str(k): summary([r for r in rows if sizes[r["task"]] == k], plan["budget"])
              for k in sorted(set(sizes.values()))}
    return dict(format=FORMAT, corpus_id=d2journal.digest(corpus), training_id=training_id,
                features=d25model.FEATURES[:], **train, runs=rows,
                summary=summary(rows, plan["budget"]), strata=strata,
                distinct=dict(training=len(jobs), evaluation=len(tests)))


def run(plan, corpus, *, workers=1, progress=None):
    d25bgen.verify(plan, corpus, replay=True, workers=workers, progress=progress)
    return _build(corpus, workers, True, progress=progress)


def verify(plan, corpus, report, *, replay=False, workers=1, progress=None):
    if type(report) is not dict or report.get("format") != FORMAT:
        raise ValueError("expected a D2.5b result")
    checked = d25bgen.verify(plan, corpus, replay=replay, workers=workers, progress=progress)
    expected = _build(corpus, workers, replay, saved=report, progress=progress)
    _same(expected, report, "results")
    return dict(mode="Lean" if replay else "integrity", references=checked,
                proof_counts=expected["distinct"] if replay else {},
                wins={m: s["wins"] for m, s in expected["summary"].items()})


def trace(corpus, report, name, method, replica):
    """Reconstruct one trial for inspection. Use verify for the whole report."""
    if type(report) is not dict or report.get("corpus_id") != d2journal.digest(corpus):
        raise ValueError("mismatched D2.5b corpus")
    d25bgen.validate(corpus["plan"])
    case = next((c for c in corpus["cases"] if c["task"]["name"] == name), None)
    if case is None or method not in d25.METHODS or type(replica) is not int:
        raise ValueError("unknown trial")
    key = "training" if case["split"] == "train" else "runs"
    trials = report.get(key)
    if type(trials) is not list:
        raise ValueError("missing trial records")
    item = next((r for r in trials if type(r) is dict and
                 (r.get("task"), r.get("method"), r.get("replica")) == (name, method, replica)), None)
    if item is None:
        raise ValueError("trial absent")
    try:
        return _trial(case["task"], corpus["plan"], report["model"], method, replica, item)[0]
    except (TypeError, IndexError, KeyError) as exc:
        raise ValueError("invalid D2.5b trace data") from exc
