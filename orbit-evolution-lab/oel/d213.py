"""D2.13 table-only search, attribution checks and portable definitions."""

from itertools import islice, product

from . import counter, d2journal, d27lean, d213fit, d213lang, priced, rank_search, scanner

FORMAT = "oel.d213.ingredients.v1"
BUDGET = 16


def encode(result):
    """Keep each regression run on one line, including its search trace."""
    if "cases" not in result or type(result["cases"]) is not list:
        return d2journal.encode(result) + "\n"
    meta = {k: v for k, v in result.items() if k != "cases"}
    lines = [d2journal.encode(meta)[:-1] + ',"cases":[']
    for i, case in enumerate(result["cases"]):
        info = {k: v for k, v in case.items() if k != "runs"}
        lines.append(d2journal.encode(info)[:-1] + ',"runs":[')
        lines.append(",\n".join(map(d2journal.encode, case["runs"])))
        lines.append("]}" + ("," if i+1 < len(result["cases"]) else ""))
    return "\n".join([*lines, "]}\n"])


def _ordered():
    for n in range(1, d213lang.STATES + 1):
        for i, shape in enumerate(rank_search.shapes(n)):
            yield shape, f"reader({n},{i})"


def _conflicts(table, shape):
    return sum(d213fit._dominated(shape, x, y) for gap in (1, 2)
               for x, y in d213fit._gains(table, gap))


def _options(rows, method, name=None):
    """Keep direct and restored vocabularies independent of the catalog."""
    bare = ((0, 0), "bit")
    if method == "ordered":
        yield from _ordered()
    elif method in ("generate", "syntax", "without"):
        pool = d213lang.catalog(rows)
        if method == "without":
            del pool[d213lang.compile_term(rows, name)]  # drop all aliases
        if method == "syntax":
            yield from pool.items()
        else:
            table = scanner.table(rows)
            # Stable order breaks ties by expression size, then primitive order.
            yield from sorted(pool.items(), key=lambda item: _conflicts(table, item[0]))
    else:
        yield bare
        if method in ("base", "remove"):
            return
        if method == "direct":
            name = "scan(bit)"
        elif method not in ("restore", "transfer"):
            raise ValueError("unknown search control")
        shape = d213lang.compile_term(rows, name)
        if shape is not None and shape != bare[0]:
            yield shape, name


def _certificate(table, args):
    body = priced.produce(table, args, max_states=d213lang.STATES)
    priced.check(table, args, body, max_states=d213lang.STATES)
    return d2journal.digest(body)


def _run(rows, method, name=None):
    """Start with no fitted parameters. Recompute every try, including controls."""
    table = scanner.table(rows)
    trace = []
    run = dict(method=method, source=None, attempts=0, winner=None, trace=trace)
    if name is not None:
        shape = d213lang.compile_term(rows, name)
        run.update(ingredient=name, instantiated=None if shape is None else list(shape))
    for shape, term in islice(_options(rows, method, name), BUDGET):
        for gap in (1, 2):
            witness = next((x for x, y in d213fit._gains(table, gap)
                            if d213fit._dominated(shape, x, y)), None)
            args = d213fit.fit(rows, shape, gap)
            outcome = "accepted" if args else "unsat" if witness is None else "witness"
            trace.append(dict(definition=term, gap=gap, states=len(shape)//2,
                              outcome=outcome, witness=witness))
            run["attempts"] += 1
            if args is not None:
                run["winner"] = dict(definition=term, reader=args,
                                     certificate=_certificate(table, args))
                return run
    return run


def _marked_runs(rows):
    """Independent M11 alternative. There is no Lean export for this method."""
    table = scanner.table(rows)
    grid = product(([1, 0], [0, 1]), range(2), range(3), (1, 2))
    for i, (mark, floor, delay, period) in enumerate(grid, 1):
        args = dict(mark=mark, floor=floor, delay=delay, period=period)
        try:
            proof = counter.produce(table, args)
        except ValueError:
            # Inference is incomplete. A missed proposal proves nothing.
            continue
        counter.check(table, args, proof)
        return dict(attempts=i, winner=args, certificate=d2journal.digest(proof))
    return dict(attempts=i, winner=None)


def _input(task):
    if type(task) is not dict or set(task) != {"rows", "goal"} or task["goal"] != "cycles":
        raise ValueError("supply only rows and the goal 'cycles'")
    scanner.table(task["rows"])
    return task["rows"]


def solve(task):
    """Only the rows and proposition enter. No access to a fixture or reference."""
    rows = _input(task)
    runs = [_run(rows, method) for method in ("generate", "base", "direct", "ordered", "syntax")]
    winner = runs[0]["winner"]
    if winner and winner["definition"] != "bit":
        name = winner["definition"]
        runs.extend(_run(rows, method, name if method != "remove" else None)
                    for method in ("remove", "restore", "without"))
        if runs[-3]["winner"] != runs[1]["winner"]:
            raise RuntimeError("base solver changed on removal")
        if not runs[1]["winner"] and runs[-2]["winner"] != winner:
            raise RuntimeError("restoring the unpriced definition failed")
    return dict(rows=rows, goal=task["goal"], runs=runs, counter=_marked_runs(rows))


def extract(result):
    """Retain only a generated term. Never pass a fitted reader to another run."""
    run = result["runs"][0]
    if run["method"] != "generate":
        raise ValueError("expected a fresh generation run")
    win = run["winner"]
    if not win or win["definition"] == "bit":
        return None
    return {"definition": win["definition"]}


def reuse(task, ingredient):
    """The sole channel from another search is one expression in the grammar."""
    rows = _input(task)
    if type(ingredient) is not dict or set(ingredient) != {"definition"}:
        raise ValueError("only an unpriced definition may transfer")
    name = ingredient["definition"]
    if type(name) is not str or name not in d213lang.TERMS or name == "bit":
        raise ValueError("expected a nonempty stream program")
    return dict(rows=rows, goal=task["goal"], runs=[_run(rows, "base"),
                _run(rows, "transfer", name)])


def replay(cases, export=None):
    """Audit prices on reconstructed runs. panel.verify checks search provenance."""
    seen = set()
    sources = {}
    for case in cases:
        rows = case["rows"]
        table = scanner.table(rows)
        for run in case["runs"]:
            win = run["winner"]
            if win is None:
                continue
            args = win["reader"]
            if run["method"] == "ordered":
                shape = next((s for s, term in islice(_ordered(), BUDGET)
                              if term == win["definition"]), None)
            else:
                shape = d213lang.compile_term(rows, win["definition"])
            if not shape or list(shape) != args["next"]:
                raise ValueError("reader differs from prefix definition")
            digest = _certificate(table, args)
            if digest != win["certificate"]:
                raise ValueError("price certificate differs from reconstruction")
            key = d2journal.encode([rows, args])
            if key in seen:
                continue
            source = d27lean.replay_table(rows, args)
            code = sum((2*q+b)*6**i for i, (q, b) in enumerate(rows))
            sources[f"Scanner{code}_{digest[:16]}.lean"] = source
            seen.add(key)
    if export is not None:
        export.mkdir()
        for name, source in sources.items():
            (export / name).write_text(source, encoding="utf-8")
    return len(seen)
