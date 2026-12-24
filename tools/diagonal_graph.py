"""Rebuild the diagonal certificates from Claude's JSON using integer arithmetic.

Run with python3 -B tools/diagonal_graph.py. No search code, solver or external
libraries are needed. The generated graphs are witnesses for the Lean checker.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
from math import lcm
from pathlib import Path
import re

DIRECTORY = (Path(__file__).resolve().parents[1] /
             "claude/review/checks/coordinate-change/diagonal-price")
DIGITS = "^abcdef"


@dataclass
class Graph:
    c: int
    p: bool
    q: int
    span: int
    src: int
    dst: int
    scale: int
    weights: dict[int, int]
    end: dict[int, int]
    rows: list[tuple[int, int, int, int, int]]
    links: list[list[int]]


def _key(word):
    """Three bits per letter, with zero reserved for initial padding."""
    result = 0
    for ch in word:
        result = 8 * result + DIGITS.index(ch)
    return result


def _prices(data):
    values = {word: Fraction(v) for word, v in data["w"].items()}
    scale = lcm(*(v.denominator for v in values.values()))
    weights = {}
    for word, value in values.items():
        if len(word) != 5 or not re.fullmatch(r"\^*[a-f]+\$*", word):
            raise ValueError(f"Malformed price key {word}")
        if abs(value) > 64 or (value < 0 and "^" not in word and "$" not in word):
            raise ValueError(f"Weight out of bounds at {word}")
        if "$" not in word:
            weights[_key(word)] = int(scale * value)

    # Fold all four terminal windows into one charge per history. A short
    # nonempty word still has initial ^ padding in its four-letter history.
    end = {0: 0}
    for n in range(1, 5):
        for letters in product(DIGITS[1:], repeat=n):
            history = "^" * (4 - n) + "".join(letters)
            amount = sum(values.get(history[j-1:] + "$" * j, 0) for j in range(1, 5))
            if amount:
                end[_key(history)] = int(scale * amount)
    # With even-level appending on 13815 the empty trimmed word becomes
    # 'a'. Price the empty word at the price of that successor. Every
    # subsequent word ends in 'a' or 'b', so it cannot be empty.
    if data["code"] == 13815:
        end[0] = scale + weights.get(_key("^^^^a"), 0) + end.get(_key("^^^a"), 0)
    return scale, weights, end


def _credits(count, edges):
    """Maximum accumulated output minus input cost, before the end charges."""
    best = [None] * count
    best[0] = 0
    # Every vertex is reachable. After count - 1 rounds every simple path
    # is covered. A further improvement implies a positive cycle.
    for _ in range(count):
        changed = False
        for i, j, delta in edges:
            if best[i] is None:
                continue
            candidate = best[i] + delta
            if best[j] is None or best[j] < candidate:
                best[j] = candidate
                changed = True
        if not changed:
            return best
    raise ValueError("Positive cycle in diagonal price graph")


def _graph(c, p, q, src, dst=None, prices=None):
    """Each vertex stores two histories and the bits entering two sweeps.

    Entry graphs need two previous letters. Cost graphs need four. Mask 0
    accepts all inputs. If dst is omitted, collect the output mask directly.
    """
    span = 8 if prices is None else 512
    scale, weights, end = prices or (0, {}, {})
    row = [c // 6**y % 6 for y in range(6)]
    seen = 0

    def read(h, y):
        if h % 64 == 0 and y == q:
            return 0, 0, 0
        return ((h % span) * 8 + y + 1, scale + weights.get(h * 8 + y + 1, 0),
                1 << ((h % 64) * 8 + y + 1))

    vertices = [(0, 0, 0, 0)]
    ids = {vertices[0]: 0}
    links, edges, terminal = [], [], []
    for i, (h, k, b, d) in enumerate(vertices):
        targets = [0] * 6
        for y in range(6):
            h1, cost_in, bit = read(h, y)
            if src and bit and not src & bit:
                continue
            # Sweep one consumes y and b. Sweep two consumes its cell and d.
            first = (row[y] // 2) * 2 + b
            second = (row[first] // 2) * 2 + d
            k1, cost_out, out_bit = read(k, second)
            seen |= out_bit
            state = (h1, k1, row[y] % 2, row[first] % 2)
            if state not in ids:
                ids[state] = len(vertices)
                vertices.append(state)
            targets[y] = ids[state]
            edges.append((i, targets[y], cost_out - cost_in))
        links.append(targets)

        # Odd levels append before the second sweep, even levels after it.
        # Check this edge even at the root (including all-quiet prefixes).
        last = (row[b] // 2) * 2 + d if p else d
        k1, cost, out_bit = read(k, last)
        seen |= out_bit
        terminal.append(cost + end.get(k1, 0) - end.get(h, 0))

    if dst is None:
        dst = seen
    if not dst or seen & ~dst:
        raise ValueError(f"Output outside target language for {c}")
    best = _credits(len(vertices), edges)
    if max(x + y for x, y in zip(best, terminal)) > 0:
        raise ValueError(f"Price increases at a word end for {c}")
    rows = [(*state, value) for state, value in zip(vertices, best)]
    return Graph(c, p, q, span, src, dst, scale, weights, end, rows, links)


def graphs(code: int) -> list[Graph]:
    """Return the language entry steps followed by weighted closure."""
    if code not in (40374, 13815):
        raise ValueError(f"No diagonal certificate for {code}")
    data = json.loads((DIRECTORY / f"price_{code}.json").read_text())
    p = code == 40374
    if (data["code"], data["conv"], data["KW"], data["k"]) != (
            code, "odd" if p else "even", 3, 5):
        raise ValueError("Wrong code, parity or window length")
    q, = (y for y in (0, 2, 4) if code // 6**y % 6 == y)
    allowed = 0
    for word in data["allowed"]:
        if len(word) != 3 or not re.fullmatch(r"\^*[a-f]+", word):
            raise ValueError(f"Malformed language key {word}")
        allowed |= 1 << _key(word)
    result = []
    if p:
        result.append(_graph(code, p, q, 0))
    result.append(_graph(code, p, q, result[-1].dst if p else 0, allowed))
    result.append(_graph(code, p, q, allowed, allowed, _prices(data)))
    return result


if __name__ == "__main__":
    for code in (40374, 13815):
        for graph in graphs(code):
            print(f"{code}: {graph.src.bit_count() or 'all'} -> {graph.dst.bit_count()} "
                  f"windows, {len(graph.rows)} vertices, scale {graph.scale}")
