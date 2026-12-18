"""Small path diagnostic and exhaustive check of six supplied words only.

ABN Table 1 supplies the planar controls. The tree uses the maximum of
the normalized height, not the rotation used in LatticeLongBounds.py.
Each row stores its original value, current value, witness bits and
eligibility to be the maximum. Coordinates are nonnegative magnitudes.
"""
from random import Random
from statistics import median

from LatticeShortCounts import limit_at

CONTROLS = {
    (84, 53): [(527, 461), (1511, 1134), (1117, 903), (1033, 1012), (934, 907)],
    (103, 65): [(249, 199)],
}


def start(q, a):
    return [(x, x, 0, True) for x in range(1, limit_at(q, a) + 1)]


def advance(q, a, t, b, rows, active):
    """One candidate edge from t elapsed ticks and b active ticks."""
    new_b = b + int(active)
    if (t == 0 and not active) or new_b > a or t + 1 - new_b > q - a:
        return []
    diff = a * (t + 1) - q * new_b
    den = 3**a - 2**q
    first = 3**(a - 1)
    kept = []
    cut = covered = bits = 0
    for x, y, mask, possible in rows:
        if y % 2:
            if not active or den * y < first:
                continue
            mask |= 1 << b
        v = (3*y // 2) if active else (y // 2)
        if possible:
            possible = (v**a << max(0, diff)) <= (x**a << max(0, -diff))
        kept.append((x, v, mask, possible))
        bits |= mask
        if possible:
            cut = len(kept)
            covered = bits
    if covered != (1 << new_b) - 1:
        return []
    return kept[:cut]


def closing_values(word):
    """All positive magnitudes able to return along a fixed branch word.

    Use the word's own numerator bound, independently of the height test.
    Reverse each active step via the inverse of floor(3*y/2).
    """
    q, a = len(word), sum(word)
    numerator = 0
    for t, active in enumerate(word):
        if active:
            numerator = 3 * numerator + (1 << t)
    bound = numerator // (3**a - 2**q)
    values = set()
    for x in range(1, bound + 1):
        y = x
        for active in reversed(word):
            if not active:
                y *= 2
            elif y % 3 == 2:
                break
            else:
                y = (2*y + 1) // 3
        else:
            if y == x:
                values.add(x)
    return bound, values


def control(q, a, pair):
    """Rotate a known cycle and verify that every row it needs survives."""
    phases = []
    state = pair
    for _ in range(q):
        if state in phases:
            raise AssertionError("early return")
        phases.append(state)
        if any(y % 2 for y in state):
            state = tuple(3*y // 2 for y in state)
        else:
            state = tuple(y // 2 for y in state)
    if state != pair:
        raise AssertionError("failed return")
    word = [any(y % 2 for y in xs) for xs in phases]
    if sum(word) != a:
        raise AssertionError("wrong active count")
    bound, values = closing_values(word)
    if values != set(pair):
        raise AssertionError((pair, values))
    for i in (0, 1):
        if not any(xs[i] % 2 and xs[1-i] % 2 == 0 for xs in phases):
            raise AssertionError((pair, i, "redundant coordinate"))
    print(f"  {pair}: word bound={bound}, all returning magnitudes={sorted(values)}")
    # Common positive factor 2^(q*a) avoids any negative shift.
    # E leaves the height unchanged. Go to the active end of a plateau.
    j = max((t for t in range(q) if word[t]), key=lambda t:
            max(phases[t])**a << (a*t + q*(a - sum(word[:t]))))
    rows = start(q, a)
    b = 0
    small = None
    for t, active in enumerate(word[j:] + word[:j]):
        rows = advance(q, a, t, b, rows, active)
        b += int(active)
        current = {x: v for x, v, _, _ in rows}
        if any(current.get(x) != v for x, v in zip(phases[j], phases[(j+t+1) % q])):
            raise AssertionError((pair, t, "lost coordinate"))
        if not any(x == max(phases[j]) and ok for x, _, _, ok in rows):
            raise AssertionError((pair, t, "lost maximum"))
        if small is None and len(rows) <= 6:
            small = t + 1
    print(f"    height start={phases[j]}, <=6 rows at tick {small}, final rows={len(rows)}")
    return min(tuple(word[t:] + word[:t]) for t in range(q))


def probe(q, a, rng):
    """Knuth's estimator for tree nodes only. Excludes subset replay costs."""
    rows = start(q, a)
    b = 0
    weight = total = 1
    for t in range(q):
        if len(rows) <= 6:
            break
        children = []
        for active in (False, True):
            child = advance(q, a, t, b, rows, active)
            if child:
                children.append((child, b + int(active)))
        if not children:
            break
        weight *= len(children)
        total += weight
        rows, b = rng.choice(children)
    return total


if __name__ == "__main__":
    for (q, a), pairs in CONTROLS.items():
        print(f"q={q}, a={a}")
        if len({control(q, a, pair) for pair in pairs}) != len(pairs):
            raise AssertionError("duplicate cyclic word")
        rng = Random(2465)
        samples = [probe(q, a, rng) for _ in range(32)]
        print(f"  32 path estimates of nodes, min={min(samples)}, median={median(samples)},"
              f" mean={sum(samples)/len(samples):.1f}, max={max(samples)}")
