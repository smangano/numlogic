"""D1 syntax only. The census and scheduler never see table contents.

At each increasing cost rotate live scopes, within each scope rotate live
operators, and within each operator rotate ordered pairs of term kinds
(lit, v, w, p, l, h, +w). Visit one child per turn. Each rotation starts in
ascending SHA-256 order of the child's UTF-8 path, breaking ties by name.
Paths extend D1/order/{seed}/{cost} with /scope, /op, /leftkind/rightkind.

Within a leaf, index consecutive Cartesian blocks by guard in FREEZE order,
then increasing left price. The right price is forced. Terms are lexical,
right varies before left, and table binding varies fastest (b then a as
sort keys). Split SHA-256(path + "/permute") into big-endian halves for
start and stride modulo stream length. Increment the stride to the first
coprime value. This permutes every leaf without storing its claims.
"""

from bisect import bisect_right
from collections import defaultdict, deque
from hashlib import sha256
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from oel.counts import counts, enumerate_small


CAP = 21
BASE = {"S": 2, "P": 3, "T": 3}
OPS = ("=", "<=", "<")
COMMON = {"-": 0, "even": 2, "odd": 2, "wide": 4}
GUARDS = {"S": COMMON, "P": COMMON | {"tail": 3, "width": 3}, "T": COMMON}


def _terms(scope):
    for i in range(3):
        yield str(i), i + 1, "lit"
    for k in range(7):
        price = 2 + (1 + k.bit_length() if k else 0)
        for table in ("AB" if scope == "T" and k else "A"):
            for var in ("xy" if scope == "P" else "x"):
                for kind in ("v", "w", "p", "l", "h", "+w"):
                    yield f"{kind}{table}{k}{var}", price + (2 if kind == "+w" else 0), kind


def _rules():
    """Count syntax per binding. The absent guard needs no zero-price tree."""
    for scope, base in BASE.items():
        term = scope + ".term"
        guard = scope + ".guard"
        comparison = scope + ".comparison"
        for word, price, _ in _terms(scope):
            yield term, (word,), (), price
        for word, price in GUARDS[scope].items():
            if price:
                yield guard, (word,), (), price
        for op in OPS:
            yield comparison, (op,), (term, term), 1
        yield scope, ("-",), (comparison,), base
        yield scope, ("if",), (guard, comparison), base


def _bindings(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative table count")
    return {"S": n, "P": n, "T": comb(n, 2)}


def census(n):
    """Exact pre-filter counts. Only whole claims include binding choices."""
    totals = counts(_rules(), CAP)
    for scope, multiplicity in _bindings(n).items():
        totals[scope] = [multiplicity * size for size in totals[scope]]
    return totals


def _rotate(path, children):
    def key(name):
        return sha256(f"{path}/{name}".encode()).digest(), name

    live = deque(children[name] for name in sorted(children, key=key))
    while live:
        child = live.popleft()
        try:
            item = next(child)
        except StopIteration:
            continue
        yield item
        live.append(child)


def _leaf(path, scope, op, bindings, blocks):
    stops = []
    size = 0
    for _, lefts, rights in blocks:
        size += len(lefts) * len(rights)
        stops.append(size)
    size *= bindings
    digest = sha256(f"{path}/permute".encode()).digest()
    index = int.from_bytes(digest[:16], "big") % size
    stride = int.from_bytes(digest[16:], "big") % size
    while gcd(stride, size) != 1:
        stride += 1
    for _ in range(size):
        pair, a = divmod(index, bindings)
        b = -1
        if scope == "T":
            # Exactly b*(b-1)/2 bindings precede the block ending in b.
            b = (1 + isqrt(1 + 8 * a)) // 2
            a -= b * (b - 1) // 2
        block = bisect_right(stops, pair)
        guard, lefts, rights = blocks[block]
        if block:
            pair -= stops[block - 1]
        i, j = divmod(pair, len(rights))
        yield scope, a, b, guard, op, lefts[i], rights[j]
        index = (index + stride) % size


def _scope(path, scope, cost, bindings, terms):
    # Store references to term lists, never their Cartesian products.
    blocks = defaultdict(list)
    for guard, price in GUARDS[scope].items():
        budget = cost - BASE[scope] - 1 - price
        for i in range(1, budget):
            for left, lefts in terms.get(i, {}).items():
                for right, rights in terms.get(budget - i, {}).items():
                    blocks[f"{left}/{right}"].append((guard, lefts, rights))
    operators = {}
    for op in OPS:
        streams = {
            name: _leaf(f"{path}/{op}/{name}", scope, op, bindings, group)
            for name, group in blocks.items()
        }
        operators[op] = _rotate(f"{path}/{op}", streams)
    yield from _rotate(path, operators)


def generate(n, seed, cap=CAP, *, first=5):
    """Yield (cost, seven-field raw proposal) before any pruning or merging."""
    bindings = _bindings(n)
    if type(seed) is not int or type(cap) is not int or not 0 <= cap <= CAP:
        raise ValueError("expected an integer seed and a cost cap from 0 to 21")
    groups = {scope: {} for scope in BASE}
    for scope in BASE:
        for word, price, kind in sorted(_terms(scope)):
            groups[scope].setdefault(price, {}).setdefault(kind, []).append(word)
    for cost in range(first, cap + 1):
        path = f"D1/order/{seed}/{cost}"
        streams = {
            scope: _scope(f"{path}/{scope}", scope, cost, size, groups[scope])
            for scope, size in bindings.items() if size
        }
        for claim in _rotate(path, streams):
            yield cost, claim


def discard(claim):
    """Give the first applicable formation exclusion in FREEZE order."""
    scope, _, _, guard, _, left, right = claim
    terms = (left, right)
    positive = [t for t in terms if len(t) > 1 and t[-2] != "0"]
    if not positive:
        return "no_positive_tick"
    if scope == "P":
        variables = {t[-1] for t in terms if len(t) > 1}
        if guard != "-":
            variables.add("x")
        if guard in ("tail", "width"):
            variables.add("y")
        if variables != {"x", "y"}:
            return "missing_variable"
    if scope == "T" and {t[-3] for t in positive} != {"A", "B"}:
        return "missing_table"
    return None


def canonical(claim):
    """Normalize equality by lexical term order, preserving all other fields."""
    scope, a, b, guard, op, left, right = claim
    if op == "=" and left > right:
        left, right = right, left
    return scope, a, b, guard, op, left, right


def validate(n):
    """Check counts by direct M12 trees and scheduler sets on small controls."""
    through = 9
    rules = list(_rules())
    totals = census(n)
    # Expand at most three anonymous bindings' worth of tables in memory.
    m = min(n, 3)
    expected = set()
    direct = {}
    for typ, row in totals.items():
        multiplicity = {"S": n, "P": n, "T": n * (n - 1) // 2}.get(typ, 1)
        direct[typ] = []
        for cost in range(through + 1):
            trees = list(enumerate_small(rules, typ, cost))
            direct[typ].append(len(trees))
            if len(trees) * multiplicity != row[cost]:
                raise AssertionError((typ, cost, "census mismatch"))
            if typ not in BASE:
                continue
            for tree in trees:
                guard = "-" if tree[0] == "-" else tree[1][0]
                op, (left,), (right,) = tree[-1]
                pairs = combinations(range(m), 2) if typ == "T" else ((i, -1) for i in range(m))
                for a, b in pairs:
                    expected.add((cost, (typ, a, b, guard, op, left, right)))
    scheduled = len(expected)
    for item in generate(m, 0, through):
        if item not in expected:
            raise AssertionError(("duplicate or unexpected proposal", item))
        expected.remove(item)
    if expected:
        raise AssertionError(("missing proposal", next(iter(expected))))
    return {"through": through, "tables": n, "direct_per_binding": direct,
            "scheduler_tables": m, "scheduler_claims": scheduled}
