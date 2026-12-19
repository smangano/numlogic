"""Baselines for the proposed deceptive-machine trial (notes/orbit-feedback-design.md, board 2026-12-19 13:43).

Target as in the note: a rule passes P_n if every start 2 <= x < 2^n has some
1 <= t <= 32 with F^t(x) < x.  Eligible pair: two rules one edit apart that both
pass P_8.  Hit: exactly one passes P_12.

Grammar (mine, not Codex's registered one): expressions over x and literals 1..7
with +, &, |, ^ and shifts by a literal 1..7, depth <= 3, optionally under a
parity branch.  An edit swaps one binary operator for another, flips a shift
direction, or moves one literal by 1.

Reports
  * the hit rate and the kind of hit: deadline-only (the failing rule passes with
    deadline 1000), and small-scope equivalent (the two rules agree on every value
    below 2^8, so no observation from small starts can tell them apart);
  * top-20 hits from pools of 200 eligible pairs for rankings that use no training
    and at most the scorer's tick budget: random; Codex's simple baseline (difference
    in maximum descent time on 64 small seeds); a probe of 64 random starts between
    2^8 and 2^12; and a probe of 28 structured starts in that range (powers of two,
    all-ones, alternating bits and their neighbours).

Run:  python3 -B feedback_target_baselines.py [NPAIRS] [-v]   (about 45 s for 20000)
"""
import random

rng = random.Random(1219)
OPS = ("+", "&", "|", "^")
N0, N1, DL = 8, 12, 32
import sys
NPAIRS = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
VERBOSE = "-v" in sys.argv


def gen(d):
    if d == 0 or rng.random() < 0.3:
        return ("x",) if rng.random() < 0.6 else ("c", rng.randint(1, 7))
    if rng.random() < 0.4:
        return (rng.choice((">>", "<<")), gen(d - 1), rng.randint(1, 7))
    return (rng.choice(OPS), gen(d - 1), gen(d - 1))


def rule():
    if rng.random() < 0.3:
        return ("br", gen(3), gen(3))
    return gen(3)


def src(e):
    k = e[0]
    if k == "x":
        return "x"
    if k == "c":
        return str(e[1])
    if k in (">>", "<<"):
        return "(%s%s%d)" % (src(e[1]), k, e[2])
    if k == "br":
        return "((%s) if x & 1 else (%s))" % (src(e[1]), src(e[2]))
    return "(%s%s%s)" % (src(e[1]), k, src(e[2]))


def edits(e):
    """All one-edit neighbours of e."""
    k = e[0]
    out = []
    if k == "c":
        out += [("c", v) for v in (e[1] - 1, e[1] + 1) if 1 <= v <= 7]
    elif k in (">>", "<<"):
        out.append((">>" if k == "<<" else "<<", e[1], e[2]))
        out += [(k, e[1], v) for v in (e[2] - 1, e[2] + 1) if 1 <= v <= 7]
        out += [(k, s, e[2]) for s in edits(e[1])]
    elif k == "br":
        out += [("br", s, e[2]) for s in edits(e[1])] + [("br", e[1], s) for s in edits(e[2])]
    elif k in OPS:
        out += [(o, e[1], e[2]) for o in OPS if o != k]
        out += [(k, s, e[2]) for s in edits(e[1])] + [(k, e[1], s) for s in edits(e[2])]
    return out


FN, PASS = {}, {}


def fn(s):
    if s not in FN:
        FN[s] = eval("lambda x: " + s)
    return FN[s]


def dtime(f, x, dl):
    y = x
    for t in range(1, dl + 1):
        y = f(y)
        if y < x:
            return t
    return None


def passes(s, lo, hi, dl):
    key = (s, lo, hi, dl)
    if key not in PASS:
        f = fn(s)
        PASS[key] = all(dtime(f, x, dl) is not None for x in range(lo, hi))
    return PASS[key]


def histories(f, seeds, dl):
    return tuple(dtime(f, x, dl) for x in seeds)


def main():
    pairs = {}
    tries = 0
    while len(pairs) < NPAIRS and tries < 40 * NPAIRS:
        tries += 1
        t = rule()
        a = src(t)
        if not passes(a, 2, 1 << N0, DL):
            continue
        nb = edits(t)
        if not nb:
            continue
        b = src(rng.choice(nb))
        if a == b or not passes(b, 2, 1 << N0, DL):
            continue
        key = tuple(sorted((a, b)))
        pairs[key] = None
    pairs = list(pairs)
    print("eligible one-edit pairs: %d (from %d random parents)" % (len(pairs), tries))

    small = rng.sample(range(2, 1 << N0), 64)
    probe = rng.sample(range(1 << N0, 1 << N1), 64)
    special = sorted({v for k in range(N0, N1) for v in (
        1 << k, (1 << k) + 1, (2 << k) - 1, (2 << k) - 2, 3 << (k - 1),
        int("10" * ((k + 1) // 2) + "1" * ((k + 1) % 2), 2), int("1" + "01" * (k // 2) + "0" * (k % 2), 2))})
    assert all((1 << N0) <= v < (1 << N1) for v in special)
    print("special starts (%d): %s" % (len(special), special))
    nfail, firsts = [], []
    rows = []
    for a, b in pairs:
        pa, pb = passes(a, 2, 1 << N1, DL), passes(b, 2, 1 << N1, DL)
        hit = pa != pb
        kind = None
        if hit:
            bad = b if pa else a
            deadline_only = passes(bad, 2, 1 << N1, 1000)
            fa, fb = fn(a), fn(b)
            equiv = all(fa(y) == fb(y) for y in range(0, 1 << N0))
            kind = (deadline_only, equiv)
            fails = [x for x in range(2, 1 << N1) if dtime(fn(bad), x, DL) is None]
            nfail.append(len(fails))
            firsts.append(fails[0] in special)
            if VERBOSE: print("  HIT  fails P_12: %-40s other: %-40s  failing starts %d, first %d%s%s" % (
                bad, a if bad == b else b, len(fails), fails[0],
                "  [deadline-only]" if deadline_only else "", "  [same below 2^8]" if equiv else ""))
        fa, fb = fn(a), fn(b)
        ha, hb = histories(fa, small, DL), histories(fb, small, DL)
        mx = lambda h: max(v for v in h)
        desc_score = abs(mx(ha) - mx(hb))
        qa = sum(dtime(fa, x, DL) is None for x in probe)
        qb = sum(dtime(fb, x, DL) is None for x in probe)
        probe_score = ((qa > 0) != (qb > 0), abs(qa - qb))
        sa = sum(dtime(fa, x, DL) is None for x in special)
        sb = sum(dtime(fb, x, DL) is None for x in special)
        spec_score = ((sa > 0) != (sb > 0), abs(sa - sb))
        rows.append((hit, kind, desc_score, probe_score, ha == hb, spec_score))

    hits = [r for r in rows if r[0]]
    print("hits: %d of %d eligible pairs (%.1f%%)" % (len(hits), len(rows), 100 * len(hits) / len(rows)))
    print("  deadline-only (failing rule passes with deadline 1000): %d" % sum(r[1][0] for r in hits))
    print("  small-scope equivalent (same values on every y < 2^8):  %d" % sum(r[1][1] for r in hits))
    print("  identical descent histories on the 64 small seeds:     %d" % sum(r[4] for r in hits))
    print("  neither deadline-only nor small-scope equivalent:      %d" % sum((not r[1][0]) and (not r[1][1]) for r in hits))
    print("  probe flags exactly one rule: %d of %d hits; false flags on non-hits: %d of %d" % (
        sum(r[3][0] for r in hits), len(hits), sum(r[3][0] for r in rows if not r[0]), len(rows) - len(hits)))

    nfail.sort()
    print("  failing starts per hit: median %d; exactly one in %d hits; at most 8 in %d hits" % (
        nfail[len(nfail) // 2], sum(v == 1 for v in nfail), sum(v <= 8 for v in nfail)))
    print("  first failing start is a special start in %d of %d hits" % (sum(firsts), len(firsts)))
    print("  special-start probe flags exactly one rule: %d of %d hits; false flags on non-hits: %d" % (
        sum(r[5][0] for r in hits), len(hits), sum(r[5][0] for r in rows if not r[0])))
    R = 400
    tot = {"random": 0, "max-descent difference": 0, "probe above cutoff": 0, "special starts": 0, "oracle": 0}
    for _ in range(R):
        pool = rng.sample(rows, 200)
        keyed = {
            "random": lambda r: rng.random(),
            "max-descent difference": lambda r: (r[2], rng.random()),
            "probe above cutoff": lambda r: (r[3], rng.random()),
            "special starts": lambda r: (r[5], rng.random()),
            "oracle": lambda r: (r[0], rng.random()),
        }
        for name, k in keyed.items():
            top = sorted(pool, key=k, reverse=True)[:20]
            tot[name] += sum(r[0] for r in top)
    print("mean hits in top 20 of a pool of 200 eligible pairs (%d pools):" % R)
    for name, v in tot.items():
        print("  %-24s %.2f" % (name, v / R))


if __name__ == "__main__":
    main()
