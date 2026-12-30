"""D2.2 producer. A proposed invariant and its evidence are never a verdict."""

from collections import deque
from copy import deepcopy
from itertools import product
import json
import operator

from . import d2lang

FORMAT = "oel.d2.evidence.v1"
MAX_STATES = 64
MAX_SEED = 255
RELATIONS = {"eq": operator.eq, "le": operator.le, "lt": operator.lt}


class Unsupported(ValueError):
    """Valid language, but a rule for this expression is missing."""


def validate_table(rows, start):
    if type(rows) is not list or not 2 <= len(rows) <= 2*MAX_STATES or len(rows) % 2:
        raise ValueError("expected two rows per state")
    states = range(len(rows)//2)
    if type(start) is not int or start not in states:
        raise ValueError("invalid initial state")
    for row in rows:
        if (type(row) is not list or len(row) != 2 or
                any(type(i) is not int for i in row) or
                row[0] not in states or row[1] not in (0, 1)):
            raise ValueError("invalid scanner row")
    for q in states:
        if rows[2*flush(rows, q)][1]:
            raise ValueError("non-silent output beyond the second flush digit")


def flush(rows, q):
    return rows[2*rows[2*q][0]][0]


def validate_claim(claim):
    if type(claim) is dict and set(claim) == {"law"}:
        if d2lang.validate(claim["law"]) != "bool":
            raise ValueError("a word law must be Boolean")
        return
    if type(claim) is not dict or set(claim) != {"start", "rows", "program"}:
        raise ValueError("expected a start, rows and a program for the width deadline")
    validate_table(claim["rows"], claim["start"])
    if d2lang.validate(claim["program"]) != "int":
        raise ValueError("expected an integer measurement")


def bits(x):
    return [bool((x >> i) & 1) for i in range(x.bit_length())]


def tick(rows, start, x):
    q, value = start, 0
    for i, b in enumerate(bits(x) + [False, False]):
        q, out = rows[2*q + b]
        if i and out:
            value |= 1 << (i-1)
    return value


def orbit(rows, start, x):
    path = [x]
    for _ in range(x.bit_length()):
        path.append(tick(rows, start, path[-1]))
    return path


def _affine(program, body):
    """Reduce the two digit cases to affine forms in the old register.

    Coefficients are computed symbolically, never fitted to sample values.
    The returned source is a translation of the expression, not of its
    expected result. Lean must prove the identity for the unbounded register.
    """
    if body[:2] != ["fold", ["input"]] or body[2][0] != "int":
        raise Unsupported("need a fold of the input with a literal integer seed")
    name = body[3]
    fn = next(d for d in program["defs"] if d["name"] == name)
    (reg, _), (bit, _) = fn["params"]
    expr = d2lang.inline(program, name)

    def branch(node, b):
        # (slope, intercept, Lean expression for this branch)
        op, *args = node
        if op == "var" and args == [reg]:
            return 1, 0, "u"
        if op == "int":
            return 0, args[0], f"({args[0]})"
        if op in ("if", "digit"):
            guard = args[0]
            if guard == ["var", bit]:
                truth = b
            elif guard[0] == "bool":
                truth = guard[1]
            else:
                raise Unsupported("need a constant or the current digit as guard")
            if op == "if":
                return branch(args[1 if truth else 2], b)
            return 0, int(truth), str(int(truth))
        if op not in ("add", "sub", "mul"):
            raise Unsupported(f"no additive rule for {op}")
        a, i, s = branch(args[0], b)
        c, j, t = branch(args[1], b)
        if op == "mul":
            if a and c:
                raise Unsupported("nonlinear register update")
            slope, intercept = a*j+c*i, i*j
        else:
            sign = 1 if op == "add" else -1
            slope, intercept = a+sign*c, i+sign*j
        if max(slope.bit_length(), intercept.bit_length()) > 4096:
            raise Unsupported("coefficient budget exceeded")
        symbol = {"add": "+", "sub": "-", "mul": "*"}[op]
        return slope, intercept, f"({s} {symbol} {t})"

    return body[2][1], [branch(expr, b) for b in (False, True)]


def additive_update(program):
    if d2lang.validate(program) != "int":
        raise Unsupported("expected an integer measurement")
    seed, branches = _affine(program, program["body"])
    if seed != 0:
        raise Unsupported("need a zero initial value for the countdown")
    if [r[:2] for r in branches] != [(1, 0), (1, 1)]:
        raise Unsupported("update is outside the normalized additive proof rule")
    return [r[2] for r in branches]


def paired(program):
    """Lower a validated comparison to two folds, each with two affine cases."""
    op, *args = program["body"]
    if op not in RELATIONS:
        raise Unsupported("need equality or order between two integer folds")
    return op, _affine(program, args[0]), _affine(program, args[1])


def _pair_proposal(packet):
    program = packet["claim"]["law"]
    try:
        op, (left, f), (right, g) = paired(program)
    except (Unsupported, d2lang.ResourceLimit) as err:
        return dict(packet, kind="open", failed="expression", reason=str(err))
    # The relation itself is the candidate invariant. Check its preservation
    # for all integers, even pairs the two folds might never jointly reach.
    relation = RELATIONS[op]
    def closed(l, r):
        a, b, _ = l
        c, d, _ = r
        if a != c:
            return False
        if op == "eq":
            return b == d
        return a >= 0 and relation(b, d + (a if op == "lt" else 0))
    if relation(left, right) and all(closed(l, r) for l, r in zip(f, g)):
        return dict(packet, kind="induction")
    # A failed implication need not be a reachable violation. Look for a word.
    for n in range(7):
        for word in product((False, True), repeat=n):
            u, v = left, right
            for digit in word:
                u = f[digit][0]*u + f[digit][1]
                v = g[digit][0]*v + g[digit][1]
            if not relation(u, v):
                return dict(packet, kind="word", word=list(word))
    return dict(packet, kind="open", failed="closure",
                reason="The comparison alone is not inductive. No witness through length six.")


def derive(claim):
    """Propagate prefix differences, then check independent end obligations."""
    validate_claim(claim)
    if "law" in claim:
        raise ValueError("expected a scanner claim")
    try:
        additive_update(claim["program"])
    except (Unsupported, d2lang.ResourceLimit) as err:
        return [], "expression", str(err)
    rows, start = claim["rows"], claim["start"]
    h = [None] * (len(rows)//2)
    h[start] = 0
    queue = deque([start])
    while queue:
        q = queue.popleft()
        for b in (0, 1):
            r, out = rows[2*q+b]
            needed = h[q] + b - out
            if needed < 0 or h[r] not in (None, needed):
                conflict = "negative" if needed < 0 else f"already assigned {h[r]}"
                return [], "balance", f"State {q} on {b} requires potential {needed} at {r} ({conflict})."
            if h[r] is None:
                h[r] = needed
                queue.append(r)
    if None in h:
        return [], "coverage", "The propagation rule left unreachable states unpriced."
    if rows[2*start] != [start, 0] or rows[2*start+1][1]:
        return h, "start", "The initial state or discarded emission violates the rule."
    for i, (r, _) in enumerate(rows):
        if r == start and i != 2*start:
            return h, "finish", f"State {i//2} on {i%2} re-enters the initial state."
    for q in range(len(h)):
        if q != start and h[flush(rows, q)] != 1:
            return h, "finish", f"State {q} finishes at potential {h[flush(rows, q)]}, not 1."
    return h, None, "Balance and the final state give an exact loss of one on positive inputs."


def propose(claim):
    """Return data for independent checking or explicitly leave the claim open."""
    validate_claim(claim)
    packet = {"format": FORMAT, "claim": deepcopy(claim)}
    if "law" in claim:
        return _pair_proposal(packet)
    h, failed, reason = derive(claim)
    if failed is None:
        return dict(packet, kind="additive", potential=h)
    for x in range(MAX_SEED+1):
        if orbit(claim["rows"], claim["start"], x)[-1] != 0:
            return dict(packet, kind="witness", seed=x)
    return dict(packet, kind="open", failed=failed, reason=reason)


def submission(claim, packet):
    """Bind an untrusted packet to the requested table and typed proposal.

    Return the conclusion to ask Lean to check. No calls to the producer's
    potential inference, sample tests or counterexample finder.
    """
    validate_claim(claim)
    keys = {"format", "claim", "kind"}
    if type(packet) is not dict or packet.get("format") != FORMAT:
        raise ValueError("expected D2 evidence")
    if json.dumps(packet.get("claim"), sort_keys=True) != json.dumps(claim, sort_keys=True):
        raise ValueError("evidence belongs to a different claim")
    if "law" in claim:
        if packet.get("kind") == "induction" and set(packet) == keys:
            return "proved", paired(claim["law"])
        if packet.get("kind") == "word" and set(packet) == keys | {"word"}:
            word = packet["word"]
            if type(word) is list and len(word) <= 64 and all(type(b) is bool for b in word):
                return "refuted", paired(claim["law"])
        raise ValueError("no checkable word proof or refutation")
    if packet.get("kind") == "additive" and set(packet) == keys | {"potential"}:
        h = packet["potential"]
        n = len(claim["rows"])//2
        if type(h) is not list or len(h) != n or any(type(v) is not int or not 0 <= v <= n for v in h):
            raise ValueError("malformed potential")
        return "proved", additive_update(claim["program"])
    if packet.get("kind") == "witness" and set(packet) == keys | {"seed"}:
        if type(packet["seed"]) is not int or not 0 <= packet["seed"] <= MAX_SEED:
            raise ValueError("malformed witness")
        return "refuted", None
    raise ValueError("no checkable proof or refutation")
