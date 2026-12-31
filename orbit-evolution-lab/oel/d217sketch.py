"""D2.17 partial reader plans, with exactly the D2.16 price search per fill.

State labels and all supplied destinations stay fixed. Fill JSON nulls in
position order, lexicographically, including unreachable transitions.
Every completion consumes one attempt, even if a witness avoids fitting.
Only the caller can grant proof credit after independent Lean replay.
"""

from itertools import islice, product

from . import d213lang, d216plans


# Same maximum number of fits as D2.16's 16 ordered shapes at both strides.
MAX_COMPLETIONS = 32


def validate(plan):
    if (type(plan) is not dict or set(plan) != {"kind", "reader", "gap", "limit"}
            or type(plan["kind"]) is not str or plan["kind"] != "sketch"):
        raise ValueError("a sketch needs only kind, reader, gap and limit")
    if type(plan["limit"]) is not int or not 1 <= plan["limit"] <= MAX_COMPLETIONS:
        raise ValueError(f"limit must be between 1 and {MAX_COMPLETIONS}")
    reader = plan["reader"]
    if (type(reader) is not list or not 2 <= len(reader) <= 2*d213lang.STATES
            or not any(q is None for q in reader)):
        raise ValueError("expected a partial reader with at least one null destination")
    # Reuse the ordinary checks on the row count, fixed destinations and gap.
    d216plans.validate(dict(kind="price", gap=plan["gap"],
                            reader=[0 if q is None else q for q in reader]))


def search(rows, plan):
    """Try the specified prefix of all fills. A miss may leave untried fills."""
    validate(plan)
    reader = plan["reader"]
    states = len(reader) // 2
    holes = [i for i, q in enumerate(reader) if q is None]
    total = states ** len(holes)
    trials = []
    args = None
    for fill in islice(product(range(states), repeat=len(holes)), plan["limit"]):
        shape = reader.copy()
        for i, q in zip(holes, fill):
            shape[i] = q
        result = d216plans.search(rows, dict(kind="price", reader=shape, gap=plan["gap"]))
        attempt, = result["trace"]
        args = result["args"]
        if (result["kind"] != "price" or attempt["reader"] != shape
                or attempt["gap"] != plan["gap"]):
            raise RuntimeError("price trace belongs to another completion")
        if args is None:
            if result["status"] != "miss" or attempt["outcome"] not in ("unsat", "witness"):
                raise RuntimeError("inconsistent price miss")
        elif (result["status"] != "candidate" or attempt["outcome"] != "candidate"
              or args["next"] != shape or args["gap"] != plan["gap"]):
            raise RuntimeError("inconsistent price candidate")
        trials.append(dict(fill=list(fill), outcome=attempt["outcome"], witness=attempt["witness"]))
        if args is not None:
            break
    stop = "exhausted" if len(trials) == total else "limit"
    if args is not None:
        stop = "candidate"
    summary = dict(holes=holes, limit=plan["limit"], tested=len(trials),
                   total=total, outcome=stop, trials=trials)
    return dict(status="candidate" if args is not None else "miss", args=args, trace=[summary])
