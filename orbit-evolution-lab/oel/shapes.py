"""Sound but incomplete translation of typed syntax to the M11 proof language.

Never infer equivalence from agreement on sampled inputs. Recognize exact
register recurrences, or evaluate a one-bit expression over its entire domain.
"""

from . import driver
from .language import describe
from .scanner import table


def num(i):
    return ["n", i]


def vector(items):
    result = ["nil"]
    for value in reversed(items):
        result = ["push", value, result]
    return result


def pairwise(bit, operation, delta, combine):
    """A guarded arithmetic register followed by a second accumulator."""
    change = ["if", ["eqb", ["bit"], ["b", bit]],
              [operation, ["u"], num(delta)], num(0)]
    return ["fold", ["pair", num(0), num(0)], change, [combine, ["v"], ["new"]], ["v"]]


def history(weights, first, last):
    """Expand a sliding binary history and charge tables into ordinary syntax."""
    m = num(len(weights))
    raw = ["add", ["mul", num(2), ["u"]], ["digit", ["bit"]]]
    update = ["if", ["lt", raw, m], raw, ["add", m, ["mod", raw, m]]]
    index = ["mod", ["new"], m]
    fee = ["get", vector(weights), index]
    if first:
        crossing = ["and", ["lt", ["u"], m], ["not", ["lt", ["new"], m]]]
        fee = ["add", fee, ["if", crossing, ["get", vector(first), index], num(0)]]
    finish = ["v"]
    if last:
        finish = ["add", finish, ["get", vector(last), ["mod", ["u"], m]]]
    return ["fold", ["pair", num(1) if first else m, num(0)], update,
            ["add", ["v"], fee], finish]


def _digit(node, bit):
    op = node[0]
    if op == "bit":
        return bit
    if op == "b":
        return node[1]
    a = _digit(node[1], bit)
    if op == "flip":
        return 1-a
    b = _digit(node[2], bit)
    if op == "xor":
        return a ^ b
    if op == "both":
        return a & b
    raise ValueError("unknown digit operation")


def _vectors(node):
    if node[0] == "get":
        values, tail = [], node[1]
        while tail[0] == "push":
            values.append(tail[1])
            tail = tail[2]
        yield values
    for child in node[1:]:
        if type(child) is list:
            yield from _vectors(child)


def translate(tree, rows):
    """Rebuild a supported M11 claim from the *entire* original program."""
    describe(tree)
    data = [list(pair) for pair in rows]
    table(data)
    if tree[0] != "main":
        return None
    op, score, *params = tree[1]
    if op == "forall":
        return None
    delay, period, *rest = [arg[1] for arg in params]
    if op == "return":
        if score == ["num", ["input"]]:
            digits = [0, 1]
        elif score[0] == "num" and score[1][0] == "map":
            digits = [_digit(score[1][1], b) for b in (0, 1)]
        else:
            return None
        method = "binary"
        args = dict(rank=[[0, d] for d in digits], delay=delay, period=period)
    elif op == "split":
        for b in (0, 1):
            if score == pairwise(b, "add", 1, "max"):
                break
        else:
            return None
        method = "counter"
        args = dict(mark=[1-b, b], delay=delay, period=period, floor=rest[0])
    else:
        method = "weighted"
        args = dict(delay=delay, gap=period, extra=rest[0])
        if score == ["length", ["input"]]:
            args.update(weights=[1], first=[], last=[])
        else:
            fees = list(_vectors(score))
            if not 1 <= len(fees) <= 3:
                return None
            # Extract candidate constants, then require literal structural
            # equality, including the endpoint conditions and final charge.
            for i in (1, 2):
                if i <= len(fees) <= i + 1:
                    first = fees[1] if i == 2 else []
                    last = fees[i] if len(fees) > i else []
                    if score == history(fees[0], first, last):
                        args.update(weights=fees[0], first=first, last=last)
                        break
            if "weights" not in args:
                return None
    candidate = dict(format=driver.CLAIM, rows=data, method=method, args=args)
    try:
        driver._claim(candidate)
    except ValueError:
        return None
    return candidate
