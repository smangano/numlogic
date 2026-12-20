"""Can plain size-ordered enumeration fill the M09 cycle/growth catalogue?
(orbit-lab/DISCOVERY.md, PR 14; board 2026-12-20 08:46-08:50.)

Catalogue entry, as in DISCOVERY.md: one-edit pair (A, B) and a progression
s(q) = 2^k q + r, 1 <= k <= 4, 0 <= r < 2^k, such that for every q >= 1
  1. A^p(s(q)) = s(q) with no earlier return, for one 3 <= p <= 8;
  2. B^h(s(q)) = s(q+1) for every q ("add"), or B^h(s(q)) = s(2q) for every q
     ("double"), for one 1 <= h <= 8.
Category = (p, growth law): 12 categories, (4, add) retired as the control -> 11.

Grammar: Orbit Lab's operations (add, and, or, xor, shl, shr, parity branch),
literals 0..7, in size order:
  E1  = x, literals, (x op c), (x op x), (x << c), (x >> c)
  E2  = (e op c), (e op x), (e << c), (e >> c) for non-leaf e in E1
  rules = parity(e0, e1) for e0, e1 in E1, plus every e in E1 and E2
One edit = swap one of add/and/or/xor, flip one shift direction, or move one
literal or shift amount by 1 within 0..7 (Orbit Lab's edit kinds).

With --deep, also parity(e0, e1) with one branch from E1 and the other from E2
(about 230,000 rules, a few minutes).

Every identity is checked numerically for q = 1..4096 only. This is evidence, not
the certificate DISCOVERY.md asks for. Run: python3 -B m09_catalogue_enumeration.py
"""
import itertools
import sys
import time

BIN = ("add", "and", "or", "xor")
SYM = {"add": "+", "and": "&", "or": "|", "xor": "^", "shl": "<<", "shr": ">>"}
LIT = range(0, 8)
QMAX = 4096


def src(e):
    if e == "x":
        return "x"
    if isinstance(e, int):
        return str(e)
    op, a, b = e
    if op == "parity":
        return "((%s) if x & 1 == 0 else (%s))" % (src(a), src(b))
    return "(%s %s %s)" % (src(a), SYM[op], src(b))


def size(e):
    return 1 if not isinstance(e, tuple) else 1 + size(e[1]) + size(e[2])


def level1():
    out = ["x"] + list(LIT)
    out += [(op, "x", c) for op in BIN for c in LIT if c]
    out += [(op, "x", "x") for op in BIN]
    out += [(op, "x", c) for op in ("shl", "shr") for c in LIT if c]
    return out


def level2(e1):
    out = []
    for e in e1:
        if not isinstance(e, tuple):
            continue
        out += [(op, e, c) for op in BIN for c in LIT if c]
        out += [(op, e, "x") for op in BIN]
        out += [(op, e, c) for op in ("shl", "shr") for c in LIT if c]
    return out


def edits(e):
    if isinstance(e, int):
        return [v for v in (e - 1, e + 1) if 0 <= v <= 7]
    if e == "x":
        return []
    op, a, b = e
    out = []
    if op in BIN:
        out += [(o, a, b) for o in BIN if o != op]
    if op in ("shl", "shr"):
        out.append(("shr" if op == "shl" else "shl", a, b))
    out += [(op, s, b) for s in edits(a)] + [(op, a, s) for s in edits(b)]
    return out


FN = {}


def fn(e):
    s = src(e)
    if s not in FN:
        FN[s] = eval("lambda x: " + s)
    return FN[s]


PROG = [(k, r) for k in range(1, 5) for r in range(1 << k)]


def period(f, k, r):
    s1 = (1 << k) + r
    y, p = s1, None
    for t in range(1, 9):
        y = f(y)
        if y == s1:
            p = t
            break
    if p is None or p < 3:
        return None
    for q in range(2, QMAX + 1):
        s = (q << k) + r
        y = s
        for t in range(1, p + 1):
            y = f(y)
            if y == s and t < p:
                return None
        if y != s:
            return None
    return p


def growth(f, k, r):
    s = lambda q: (q << k) + r
    y = s(1)
    for h in range(1, 9):
        y = f(y)
        if y == s(2):
            for law, target in (("add", lambda q: s(q + 1)), ("double", lambda q: s(2 * q))):
                ok = True
                for q in range(2, QMAX + 1):
                    z = s(q)
                    for _ in range(h):
                        z = f(z)
                    if z != target(q):
                        ok = False
                        break
                if ok:
                    return h, law
            return None
    return None


def main():
    t0 = time.time()
    e1 = level1()
    e2 = level2(e1)
    rules = [("parity", a, b) for a, b in itertools.product(e1, e1)] + e1 + e2
    if "--deep" in sys.argv:
        rules += [("parity", a, b) for a, b in itertools.product(e1, e2)]
        rules += [("parity", a, b) for a, b in itertools.product(e2, e1)]
    rules = sorted(set(rules), key=lambda e: (size(e), src(e)))
    print("rules: %d (sizes %d..%d)" % (len(rules), size(rules[0]), size(rules[-1])))
    best = {}
    cycles = 0
    for a in rules:
        fa = fn(a)
        for k, r in PROG:
            p = period(fa, k, r)
            if p is None:
                continue
            cycles += 1
            for b in edits(a):
                g = growth(fn(b), k, r)
                if g is None:
                    continue
                cat = (p, g[1])
                cand = (size(a) + size(b), src(a), src(b), k, r, g[0])
                if cat not in best or cand < best[cat]:
                    best[cat] = cand
    print("(rule, progression) pairs with an exact period 3..8 on all q <= %d: %d" % (QMAX, cycles))
    print("categories filled: %d of 12 (%d of the 11 scored)" % (len(best), len([c for c in best if c != (4, "add")])))
    for cat in sorted(best):
        sz, sa, sb, k, r, h = best[cat]
        print("  p=%d %-6s  s(q)=%2d*q+%-2d  h=%d   A: %s\n%34s B: %s" % (cat[0], cat[1], 1 << k, r, h, sa, "", sb))
    print("missing:", sorted(set((p, g) for p in range(3, 9) for g in ("add", "double")) - set(best)))
    print("secs %.0f" % (time.time() - t0))


if __name__ == "__main__":
    main()
