"""Bounded D2.16 search plans. Outputs are candidates for independent replay.

The caller controls which six rows and goal are eligible, and owns the
overall process limits. No IDs, supplied coefficients, file paths or
executable strings are accepted here. A miss is local to the requested
search. A solver error propagates and cannot count as a miss.
"""

from itertools import islice, product

from . import d213, d213fit, d213lang, priced, scanner


def validate(plan):
    """Validate a single plan before compiling any terms or running Z3."""
    if type(plan) is not dict or type(plan.get("kind")) is not str:
        raise ValueError("expected a search plan with one kind")
    if plan["kind"] == "increase" and set(plan) == {"kind"}:
        return
    if plan["kind"] != "price":
        raise ValueError("unknown plan kind or unexpected fields")
    if set(plan) == {"kind", "ordered"}:
        if type(plan["ordered"]) is not int or not 1 <= plan["ordered"] <= d213.BUDGET:
            raise ValueError(f"ordered must be between 1 and {d213.BUDGET}")
        return
    if set(plan) != {"kind", "reader", "gap"}:
        raise ValueError("price requires exactly reader and gap, or ordered")
    if type(plan["gap"]) is not int or plan["gap"] not in (1, 2):
        raise ValueError("gap must be one or two")
    reader = plan["reader"]
    if type(reader) is str and reader in d213lang.TERMS:
        return
    if (type(reader) is not list or not 2 <= len(reader) <= 2*d213lang.STATES
            or len(reader) % 2 or any(type(t) is not int or not 0 <= t < len(reader)//2
                                     for t in reader)):
        raise ValueError("reader must be a D2.13 term or two destinations per state")


def _options(rows, plan):
    if "ordered" in plan:
        for shape, _ in islice(d213._ordered(), plan["ordered"]):
            for gap in (1, 2):
                yield shape, gap
        return
    reader = plan["reader"]
    shape = d213lang.compile_term(rows, reader) if type(reader) is str else tuple(reader)
    yield shape, plan["gap"]


def _price(rows, table, plan, trace):
    """Fit positive bit charges 1..8 and terminal fees 0..8, as in D2.13."""
    for shape, gap in _options(rows, plan):
        if shape is None:
            trace.append(dict(reader=None, gap=gap, outcome="state_limit", witness=None))
            continue
        # A longer output using every edge at least as often, with the same
        # endpoint, defeats every positive pricing on this particular reader.
        witness = next((dict(x=x, y=y) for x, y in d213fit._gains(table, gap)
                        if d213fit._dominated(shape, x, y)), None)
        args = None if witness else d213fit.fit(rows, shape, gap)
        if args is not None:
            priced.validate(args, max_states=d213lang.STATES)
            if (args["next"] != list(shape) or args["gap"] != gap
                    or max(args["pay"] + args["end"]) > 8):
                raise RuntimeError("candidate outside requested price search")
        outcome = "candidate" if args is not None else "witness" if witness else "unsat"
        trace.append(dict(reader=list(shape), gap=gap, outcome=outcome, witness=witness))
        if args is not None:
            return args
    return None


def _increase(table, trace):
    """Enumerate exactly the credit triples for SmallMachineSlow.Increases.

    The scanner tail has already been checked. The empty word bounds each
    natural credit by two flush bits. The first credit must cover the
    discarded bit. Thus at most 2*4*4 triples need the six local checks.
    """
    flush = [out + 2*table[2*dest][1] for dest, out in table[::2]]
    tested = 0
    for w in product(range(2, flush[0]+1), range(flush[1]+1), range(flush[2]+1)):
        tested += 1
        if all(2*(i % 2) + w[i//2] <= out + 2*w[dest]
               for i, (dest, out) in enumerate(table)):
            trace.append(dict(outcome="candidate", tested=tested))
            return dict(credits=list(w))
    trace.append(dict(outcome="no_credit", tested=tested))
    return None


def search(rows, plan):
    """Find the first candidate only. Never credit proof without a separate check."""
    validate(plan)
    table = scanner.table(rows)
    trace = []
    if plan["kind"] == "price":
        args = _price(rows, table, plan, trace)
    else:
        args = _increase(table, trace)
    return dict(kind=plan["kind"], status="candidate" if args is not None else "miss",
                args=args, trace=trace)
