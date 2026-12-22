"""Longest marked run. Infer prefix inequalities, then check them locally."""

from collections import deque
from . import products


def validate(args):
    if type(args) is not dict or set(args) != {"mark", "floor", "delay", "period"}:
        raise ValueError("expected mark, floor, delay and period")
    mark = args["mark"]
    if (type(mark) is not list or len(mark) != 2 or
            any(type(b) is not int or b not in (0, 1) for b in mark)):
        raise ValueError("expected two mark bits")
    for field, upper in (("floor", 64), ("delay", 7), ("period", 8)):
        n = args[field]
        if type(n) is not int or not 0 <= n <= upper:
            raise ValueError(f"invalid {field}")
    if not 1 <= args["period"] <= 8 - args["delay"]:
        raise ValueError("expected a positive period and horizon at most eight")


def score(args, x):
    run = longest = 0
    while x:
        run = run + 1 if args["mark"][x & 1] else 0
        longest = max(longest, run)
        x >>= 1
    return longest


def _infer(rows, mark, floor):
    # Join incoming bounds on d (retained output suffix run) and d < c
    # (input suffix run). floor + 1 is the abstract value infinity.
    infinity = floor + 1
    facts, work = {}, deque()

    def add(key, bound, strict):
        if key in facts:
            cap, less = facts[key]
            bound, strict = max(cap, bound), min(less, strict)
            if (bound, strict) == facts[key]:
                return
        facts[key] = bound, strict
        work.append(key)

    for b in (0, 1):
        add((rows[b][0], b), 0, mark[b])
    while work:
        key = work.popleft()
        bound, strict = facts[key]
        for b in (0, 1):
            dest, out = rows[2*key[0]+b]
            cap = min(bound + 1, infinity) if mark[out] else 0
            less = mark[b] * (strict if mark[out] else 1)
            add((dest, b), cap, less)
    return [[q, b, cap if cap < infinity else -1, less]
            for (q, b), (cap, less) in sorted(facts.items())]


def _verify(rows, mark, floor, invariant):
    """Check induction without inference, including the final two flush bits."""
    if type(invariant) is not list or not 1 <= len(invariant) <= 6:
        raise ValueError("expected a nonempty run invariant")
    facts = {}
    for entry in invariant:
        if (type(entry) is not list or len(entry) != 4 or
                any(type(n) is not int for n in entry)):
            raise ValueError("malformed run bound")
        q, last, cap, less = entry
        if (q not in range(3) or last not in (0, 1) or not -1 <= cap <= floor
                or less not in (0, 1) or (q, last) in facts):
            raise ValueError("invalid or duplicate run bound")
        if cap == -1 and not less:
            raise ValueError(f"no bound for the output run at state {q}, bit {last}")
        facts[q, last] = cap, less

    def obligation(q, b):
        if (q, b) not in facts:
            raise ValueError("missing run bound")
        return facts[q, b]

    for b in (0, 1):
        # The first emission is dropped, so d = 0 and c = mark[b].
        if obligation(rows[b][0], b)[1] and not mark[b]:
            raise ValueError("false initial strict inequality")
    for (q, last), (cap, less) in facts.items():
        for b in (0, 1):
            dest, out = rows[2*q+b]
            limit, strict = obligation(dest, b)
            if limit >= 0 and mark[out] and (cap < 0 or cap + 1 > limit):
                raise ValueError("output run exceeds successor cap")
            if strict and (not mark[b] or (mark[out] and not less)):
                raise ValueError("strict inequality not preserved")
        if last:
            # Canonical inputs end here. Count only the flush through its
            # last 1. Trimming earlier high zeros can only reduce the maximum.
            mid, a = rows[2*q]
            _, b = rows[2*mid]
            for digit in ((a, b) if b else (a,) if a else ()):
                if not mark[digit]:
                    cap = 0
                elif cap < 0 or cap >= floor:
                    raise ValueError("flush exceeds output run bound")
                else:
                    cap += 1


def _params(args):
    return args["floor"], args["delay"], args["period"], args["mark"]


def produce(rows, args):
    validate(args)
    terminal = products.terminal(rows, *_params(args))
    invariant = _infer(rows, args["mark"], args["floor"])
    _verify(rows, args["mark"], args["floor"], invariant)
    return {"invariant": invariant, "terminal": terminal}


def check(rows, args, evidence):
    validate(args)
    if type(evidence) is not dict or set(evidence) != {"invariant", "terminal"}:
        raise ValueError("expected run invariant and terminal product")
    _verify(rows, args["mark"], args["floor"], evidence["invariant"])
    floor, delay, period, mark = _params(args)
    products.check_terminal(rows, floor, delay, period, evidence["terminal"], mark)
