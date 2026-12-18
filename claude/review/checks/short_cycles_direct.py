"""Independent count of cycles of length 2, 5 and 8 of the shared-branch map,
by solving for periodic coordinates word by word (no tree, no H).

For a primitive branch word w of length q with a A ticks and a parity vector
r for its A ticks, a coordinate following w periodically satisfies
  (2^q - 3^a) x = B(w, r),
so x = B / (2^q - 3^a) must be an integer whose own parities match r (and be
even at every E).  V_w is the set of such nonzero x.  A reduced cycle with
word w is a subset of V_w with an odd element at every A tick.  Both signs
are covered: x > 0 when 2^q > 3^a, x < 0 when 2^q < 3^a.
"""
import collections
import itertools
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from count_reduced_orbits import count_covers   # noqa: E402


def step(v, b):
    return (3 * v + (v % 2)) // 2 if b == "A" else v // 2


def primitive(w):
    q = len(w)
    return all(w != w[d:] + w[:d] for d in range(1, q))


def values(w):
    a = w.count("A")
    den = 2 ** len(w) - 3 ** a
    out = set()
    for r in itertools.product((0, 1), repeat=a):
        # 2^q x_q = 3^a x + sum over A ticks t of r 3^(A ticks after t) 2^t
        num_scaled, i = 0, 0
        for t, b in enumerate(w):
            if b == "A":
                later_a = w[t + 1:].count("A")
                num_scaled += r[i] * 3 ** later_a * 2 ** t
                i += 1
        if den == 0 or num_scaled % den:
            continue
        x = num_scaled // den
        y, ok, i = x, True, 0
        for b in w:
            if b == "E" and y % 2:
                ok = False
            if b == "A":
                if y % 2 != r[i]:
                    ok = False
                i += 1
            y = step(y, b)
        if ok and y == x and x != 0:
            out.add(x)
    return sorted(out)


def main():
    for q in (2, 5, 8):
        seen = set()
        tally = {1: collections.Counter(), -1: collections.Counter()}
        for w in map("".join, itertools.product("AE", repeat=q)):
            cw = min(w[i:] + w[:i] for i in range(q))
            if cw in seen or not primitive(cw):
                continue
            seen.add(cw)
            V = values(cw)
            if not V:
                continue
            sign = 1 if V[0] > 0 else -1
            r = count_covers(V, cw)
            for k, c in enumerate(r):
                if c:
                    tally[sign][k] += c
            if any(r):
                print("length %d word %s  V = %s  by k: %s"
                      % (q, cw, V, {k: c for k, c in enumerate(r) if c}))
        print("length %d: nonnegative r_k = %s; with negative entries r_k = %s"
              % (q, dict(sorted(tally[1].items())), dict(sorted(tally[-1].items()))))


if __name__ == "__main__":
    main()
