"""Small controls in notes/1494-alternatives.md. No search for prices or for orbits."""
from pathlib import Path
import sys

import SmallMachine1494Prices as words
from SmallMachine1494Pairs import TABLE, scan

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude/review/checks/q-prices"))
import verify as q


def pairs(w, a, b):
    return sum(w[i] == a and w[j] == b for j in range(len(w)) for i in range(j))


def quadratic(w):
    return len(w) + pairs(w, "A", "B") + 6 * pairs(w, "B", "A")


def selected(w):
    return 3 if w.rstrip("A").endswith("B") else w.count("B")


def score_controls():
    for w, drops in zip(words.SMALL, [(42, -6, 3, 1), (-72, 14, 9, 2)]):
        v = words.period(w)
        diff = (pairs(w, "A", "B") - pairs(v, "A", "B"),
                pairs(w, "B", "A") - pairs(v, "B", "A"),
                quadratic(w) - quadratic(v), selected(w) - selected(v))
        assert diff == drops
        print("input minus output (AB, BA, quadratic, selected):", diff)
    # A real one-period failure of both proposed scores.
    w = q.name(q.real_word(6575104))
    v = words.period(w)
    assert selected(w) == selected(v) == 3
    assert (quadratic(w), quadratic(v)) == (83, 197)
    print("6575104:", w, "->", v, "selected 3 -> 3, quadratic 83 -> 197")
    path = ["B", "CA", "BA", "CBA", ""]
    for w, v in zip(path, path[1:]):
        assert words.send(w).lstrip("A") == v
    print("one-cell control:", path, "quadratic scores:", list(map(quadratic, path)))
    assert quadratic("BA") < quadratic("CBA")


def seven(w):
    """Count C (state 2) after exactly seven As."""
    return sum(letter == 2 and memory[2] == 7
               for memory, letter in q.items(w)[0])


def family_controls():
    def price3(u):
        return max(145 - len(u), 3 * seven(u))

    # Exact checks at the specified shifts only.
    for b, m in [(13576, 21), (13576, 85), (13576, 149), (6468096, 150)]:
        w = q.real_word(b << m)
        v = q.period(w)
        assert v is not None and q.name(v) == words.period(q.name(w))
        print(b, "shift", m, "seven:", seven(w), "->", seven(v),
              "scaled maximum:", price3(w), "->", price3(v))
        assert (price3(w) > price3(v)) == (b == 13576)


def trace(x, ticks):
    rows, moves = [x], ""
    for _ in range(ticks):
        y = scan(0, x) >> 1
        moves += {1: "G", -2: "S"}[y.bit_length() - x.bit_length()]
        rows.append(y)
        x = y
    return rows, moves


def inverse(q0, y):
    x, i = 0, 0
    while q0 or y:
        b = (y & 1) ^ int(q0 != 0)
        x |= b << i
        q0 = TABLE[q0][b][0]
        y >>= 1
        i += 1
    return x


def ball(x):
    reached = {x}
    for _ in range(8):
        reached |= {op(state, y) for y in reached for state in range(3)
                    for op in (scan, inverse)}
    return reached


def distance_control():
    x = 0
    for a in "BBABABBABCAAAAAB":
        x = scan("ABC".index(a), x)
    rows, moves = trace(x, 20)
    y = rows[18]
    assert moves == "SGGSGGSGGGSGGGSGGGSG" and (x, y) == (7650572, 61152103)
    left, right = ball(0), ball(y)
    assert left.isdisjoint(right)
    for r in left | right:
        for state in range(3):
            assert scan(state, inverse(state, r)) == r == inverse(state, scan(state, r))
    print("radius-eight balls at 0 and", y, "are disjoint:", len(left), len(right))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the controls.")
    score_controls()
    family_controls()
    rows, moves = trace(130, 12)
    assert moves == "GGGS" * 3 and rows[4::4] == [381, 710, 1420]
    print("shrink checkpoints from 130:", rows[4::4])
    distance_control()
