"""Independent check of Codex's reductions for periods 84 and 103 (board,
2026-12-18 17:54-18:06) and an independent Knuth estimate of the tree size.

1. Active-count reduction.  At a minimum of q*b_t - a*t the i-th active tick
   (from 0) sits at p_i <= floor(q i / a), and every magnitude satisfies
   (3^a - 2^q) y = sum eps_i 2^p_i 3^(a-1-i) <= sum 2^floor(qi/a) 3^(a-1-i).
   Print that bound for every feasible a, and replay every support in the box
   for the a whose bound is small.
2. Tree at a maximum of H = x^a 2^(a t - q b) (Codex's rules, my code):
   rows y0 = 1..X; first tick A; E removes odd rows; at A an odd row needs
   D*y >= 3^(a-1); a row stays an eligible maximum while
   y_t^a 2^(a t) <= y0^a 2^(q b_t); rows above the largest eligible y0 go;
   every past A keeps an odd witness; exactly a A ticks and q-a E ticks.
   A node with at most 6 rows is a leaf (subsets are then replayed exactly).
   Knuth's estimator: random root-to-leaf paths, uniform among children.
"""
import math
import random
import sys


def numerator_bound(q, a):
    D = 3 ** a - 2 ** q
    return sum(2 ** ((q * i) // a) * 3 ** (a - 1 - i) for i in range(a)) // D


def step(y, A):
    return (3 * y - (y & 1)) // 2 if A else y // 2


def replay_box(q, a_set, box):
    """Supports of magnitudes in [1, box]: any with least period q and a A's?"""
    hits = 0
    for mask in range(1, 1 << box):
        s = tuple(v for v in range(1, box + 1) if mask >> (v - 1) & 1)
        x, acts = s, 0
        for t in range(1, q + 1):
            A = any(v & 1 for v in x)
            acts += A
            x = tuple(step(v, A) for v in x)
            if x == s:
                break
        if x == s and t == q and acts in a_set:
            hits += 1
    return hits


def children(node, q, a, D, lo_odd, slope):
    t, b, rows, wits = node
    out = []
    # A
    if b < a and any(y & 1 for _, y, _ in rows):
        new, w = [], []
        for y0, y, el in rows:
            if y & 1 and D * y < lo_odd:
                continue                      # cannot be odd at an active tick
            if y & 1:
                w.append(y0)
            ny = step(y, True)
            # eligibility: log2(ny) + (t+1) <= log2(y0) + slope*(b+1)
            el2 = el and (math.log2(ny) + t + 1 <= math.log2(y0) + slope * (b + 1) + 1e-9)
            new.append((y0, ny, el2))
        if w:
            top = max((y0 for y0, _, e in new if e), default=None)
            if top is not None:
                new = [r for r in new if r[0] <= top]
                ws = wits + (frozenset(w),)
                keep = {r[0] for r in new}
                if all(x & keep for x in ws):
                    out.append((t + 1, b + 1, new, ws))
    # E
    if t > 0 and (t - b) < q - a:
        new = [(y0, y // 2, el) for y0, y, el in rows if y % 2 == 0]
        top = max((y0 for y0, _, e in new if e), default=None)
        if top is not None:
            new = [r for r in new if r[0] <= top]
            keep = {r[0] for r in new}
            if all(x & keep for x in wits):
                out.append((t + 1, b, new, wits))
    return out


def knuth(q, a, X, samples, seed):
    D = 3 ** a - 2 ** q
    lo_odd = 3 ** (a - 1)
    slope = q / a
    rng = random.Random(seed)
    root = (0, 0, [(y, y, bool(y & 1)) for y in range(1, X + 1)], ())
    ests, deaths = [], 0
    for _ in range(samples):
        node, weight, total = root, 1, 1
        while node[0] < q and len(node[2]) > 6:
            ch = children(node, q, a, D, lo_odd, slope)
            if not ch:
                deaths += 1
                break
            weight *= len(ch)
            total += weight
            node = rng.choice(ch)
        ests.append(total)
    ests.sort()
    return ests


def main():
    for q, a0 in ((84, 53), (103, 65)):
        bounds = {a: numerator_bound(q, a) for a in range(a0, q + 1)}
        big = max(v for a, v in bounds.items() if a > a0)
        print("q=%d: numerator bound at a=%d is %d; largest bound over a>%d is %d"
              % (q, a0, bounds[a0], a0, big))
        print("   supports in [1,%d] of least period %d with a>%d: %d"
              % (big, q, a0, replay_box(q, set(range(a0 + 1, q + 1)), big)))
    for q, a, X, n in ((103, 65, 1385, 400), (84, 53, 8459, 120)):
        e = knuth(q, a, X, n, 2026)
        mean = sum(e) / len(e)
        print("q=%d: %d Knuth paths: min %d, median %d, mean %.3g, max %d"
              % (q, n, e[0], e[len(e) // 2], mean, e[-1]), flush=True)


if __name__ == "__main__":
    main()
