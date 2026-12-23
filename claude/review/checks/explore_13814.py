"""Machine 13814: the exploratory experiments that led from the V-lock counter to the barrier argument.

These are the working scripts of 2026-12-23 (07:50 to 08:35 UTC), gathered in one file so that every step of
notes/rewriting-and-locks.md has a command.  They are experiments on samples, not checks of the final argument:
door_13814.py and streak_13814.py are the checks, and the Lean files of PR 54 are the proof.

Run from the repository root:  python3 claude/review/checks/explore_13814.py STEP [arguments]

  view PHASE REMAINDER [cells]   print the remainder (low cell first) at each lock of one run
                                 e.g.  view 3 '9*2**64' 60      (the PR 53 witness)
  crystal      on defect-free tapes the lowest t cells equal the W pattern after t ticks       (about 16 s)
  grow         the W-pattern part grows one cell per tick; width-growth streaks against width  (about 2 min)
  classes      W pattern plus three top cells: a finite system with no drift                   (under 1 s)
  sweep        scanner states along the W pattern, and every pattern-plus-top tape to width 400 (about 2 s)
  wall         the same experiment below the lowest frozen-type zero of a tape with defects    (about 2.5 min)
  composites CERT.json [...]   which composite head moves are strict under a max-plus certificate

Words: a remainder u at phase i is defect-free when every frozen-type cell (cell j with i + j odd) below the top
holds 1.  The W pattern ("crystal") at phase i is the infinite word W_i W_{i+3} W_i W_{i+3} ..., low cell first.
"""
import itertools
import json
import random
import sys
from collections import Counter

sys.path.insert(0, "claude/review/checks")
from srs_13814 import F, Q, V, W, LONG, NX, word
from lodd_13814 import encode, decode
from arctic_check_13814 import mm, ge, gt


def crystal(i, k):
    """Lowest k cells (as an integer) of the all-W tape at phase i: W_i, W_{i+3}, W_i, ..."""
    x = 0; j = i; pos = 0
    while pos < k:
        x |= W[j] << pos; pos += 5; j = (j + 3) % 6
    return x & ((1 << k) - 1)


def view(i, u, show=80):
    """Print the remainder at each lock, taking every lock as soon as it applies."""
    t = 0
    while t < 4000:
        moved = True
        while moved:
            moved = False
            for row, sh, lab in ((V, 2, 'V'), (W, 3, 'W')):
                if u % 32 == row[i]:
                    print(f"t={t:4d} {lab} phase {i} width {u.bit_length():4d}  {word(u)[:show]}")
                    i, u = (i + sh) % 6, u // 32; moved = True
        if u in (0, 1, LONG[i]):
            print(f"t={t:4d} ending phase {i} u={u}")
            break
        i, u = (i + 1) % 6, F(u ^ Q[i]); t += 1


def step_crystal():
    random.seed(3)
    bad = 0; n = 0
    for _ in range(3000):
        i = random.randrange(6); J = random.randrange(30, 120)
        z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
        u = decode(i, z, top)
        for t in range(1, 2 * J):
            u = F(u ^ Q[i]); i = (i + 1) % 6
            k = min(t, u.bit_length() - 3)
            if k <= 0: break
            n += 1
            if (u & ((1 << k) - 1)) != crystal(i, k): bad += 1
    print(f"lowest t cells equal the W pattern after t ticks (random defect-free tapes): {n} checks, {bad} failures")
    bad = 0
    for i in range(6):
        for k in range(20, 90):
            u = crystal(i, k) | (1 << k)
            v = F(u ^ Q[i])
            kk = k - 3
            if (v & ((1 << kk) - 1)) != crystal((i + 1) % 6, kk): bad += 1
    print("the W pattern maps to the W pattern of the next phase:", "ok" if bad == 0 else f"{bad} failures")
    for i in range(6): print("  phase", i, "W pattern, low cells:", word(crystal(i, 30) | (1 << 30))[:30])


def clen(i, u):
    """Number of low cells of u that agree with the W pattern at phase i."""
    n = u.bit_length(); c = crystal(i, n + 10); d = (u ^ c) & ((1 << n) - 1)
    return n if d == 0 else (d & -d).bit_length() - 1


def step_grow():
    random.seed(5)
    bad = 0; n = 0
    for _ in range(4000):
        i = random.randrange(6); J = random.randrange(10, 80)
        z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
        u = decode(i, z, top)
        for t in range(3 * J):
            c0 = clen(i, u)
            u2 = F(u ^ Q[i]); i2 = (i + 1) % 6
            if u2.bit_length() < 6: break
            c1 = clen(i2, u2); w1 = u2.bit_length()
            n += 1
            if c1 < min(c0 + 1, w1 - 3): bad += 1
            assert encode(i2, u2) is not None
            i, u = i2, u2
    print(f"the W-pattern part grows by 1 cell per tick up to 3 below the top: {n} checks, {bad} failures")
    worst = -99; n = 0
    for _ in range(20000):
        i = random.randrange(6); J = random.randrange(3, 60)
        z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
        u = decode(i, z, top); streak = 0; w_start = u.bit_length()
        for t in range(4 * J + 40):
            w0 = u.bit_length(); u = F(u ^ Q[i]); i = (i + 1) % 6; w1 = u.bit_length()
            if w1 == w0 + 1:
                if streak == 0: w_start = w0
                streak += 1; worst = max(worst, streak - w_start)
            else: streak = 0
            if w1 < 4: break
        n += 1
    print(f"over {n} random defect-free tapes, max (width-growth streak - width at its start) = {worst}")
    worst2 = -99
    for i in range(6):
        for k in range(5, 200):
            for tail in (0b1, 0b101, 0b1011, 0b10111, 0b1101):
                u = crystal(i, k) | (tail << k)
                if encode(i, u) is None: continue
                ii, uu = i, u; streak = 0; ws = uu.bit_length()
                for t in range(3 * k + 60):
                    w0 = uu.bit_length(); uu = F(uu ^ Q[ii]); ii = (ii + 1) % 6; w1 = uu.bit_length()
                    if w1 == w0 + 1:
                        if streak == 0: ws = w0
                        streak += 1; worst2 = max(worst2, streak - ws)
                    else: streak = 0
    print(f"on W-pattern-plus-tail tapes, max (streak - width at its start) = {worst2}")


def step_classes():
    def state(i, u):
        n = u.bit_length(); top3 = u >> (n - 3)
        body = u & ((1 << (n - 3)) - 1)
        return (i, n % 10, top3), n, body == crystal(i, n - 3)
    classes = {}
    for i in range(6):
        for n in range(40, 50):
            for top3 in range(4, 8):
                u = crystal(i, n - 3) | (top3 << (n - 3))
                if encode(i, u) is None: continue
                classes[(i, n % 10, top3)] = u
    print("defect-free classes (phase, width mod 10, top 3 cells):", len(classes))
    drifts = {}; closed = True; maxexc = 0
    for key, u0 in sorted(classes.items()):
        i, u = key[0], u0; seen = {}; t = 0
        while True:
            st, n, ok = state(i, u)
            if not ok or st not in classes: closed = False; break
            if st in seen:
                t0, n0 = seen[st]; drifts[key] = (n - n0, t - t0, st); break
            seen[st] = (t, n)
            u = F(u ^ Q[i]); i = (i + 1) % 6; t += 1
            maxexc = max(maxexc, u.bit_length() - u0.bit_length())
    print("regime closed (always W pattern up to 3 below the top, class always in the list):", closed)
    print("net width change per cycle -> number of classes:", dict(Counter(d[0] for d in drifts.values())))
    print("cycle lengths:", dict(Counter(d[1] for d in drifts.values())))
    print("largest width gain seen before settling:", maxexc)
    print("classes on cycles:", len({d[2] for d in drifts.values()}))


def step_sweep():
    for i in range(6):
        u = crystal(i, 120); s = 'AB'[Q[i]]; seq = []
        for j in range(120):
            seq.append(s); s = NX[(s, str((u >> j) & 1))][0]
        per10 = all(seq[j] == seq[j + 10] for j in range(100))
        print(f"phase {i}: states along the W pattern {''.join(seq[:20])}  period 10 from cell 0: {per10}")
    worst_gain = 0; worst_trans = 0; count = 0; notper = 0
    for i in range(6):
        for n in range(8, 401):
            for top3 in range(4, 8):
                u0 = crystal(i, n - 3) | (top3 << (n - 3))
                if encode(i, u0) is None: continue
                count += 1; seen = {}; ii, u = i, u0; t = 0
                while (ii, u) not in seen and t < 200:
                    seen[(ii, u)] = t; u = F(u ^ Q[ii]); ii = (ii + 1) % 6; t += 1
                    worst_gain = max(worst_gain, u.bit_length() - n)
                if (ii, u) not in seen: notper += 1
                else: worst_trans = max(worst_trans, seen[(ii, u)])
    print(f"sweep: {count} tapes (W pattern + 3 top cells, widths 8..400): not periodic within 200 ticks {notper}, "
          f"longest transient {worst_trans}, largest width gain {worst_gain}")


def wall_tick(i, cells):
    """cells: the bits (low first) below the lowest frozen-type zero at phase i.  Returns (phase, cells, advanced?).

    If the scanner arrives at the zero in state B it fills it, the next cell (a 1) is kept and the zero reappears
    two cells up, so the lower part gains the cells 1, 1.  Otherwise the zero stays.  The lowest cell always leaves.
    """
    s = 'AB'[Q[i]]; out = []
    for b in cells:
        n, o = NX[(s, str(b))]; out.append(int(o)); s = n
    out = out[1:]
    if s == 'B': return (i + 1) % 6, out + [1, 1], True
    return (i + 1) % 6, out, False


def step_wall():
    def valid(i, cells):
        off = 0 if i % 2 else 1
        return all(cells[j] == 1 for j in range(off, len(cells), 2)) and (len(cells) % 2) == off
    def cbits(i, k):
        c = crystal(i, k); return [(c >> j) & 1 for j in range(k)]
    random.seed(11); bad = 0; n = 0
    for _ in range(20000):
        i = random.randrange(6); h = random.randrange(1, 40)
        off = 0 if i % 2 else 1
        if h % 2 != off: h += 1
        cells = [1 if (j % 2) == off else random.randrange(2) for j in range(h)]
        assert valid(i, cells)
        j, c2, adv = wall_tick(i, cells); n += 1
        if not valid(j, c2): bad += 1
    print(f"the part below the zero keeps its shape after a tick: {n} checks, {bad} failures")
    drift = {}; closed = True
    for i in range(6):
        off = 0 if i % 2 else 1
        for h in range(40, 50):
            if h % 2 != off: continue
            for last in range(8):
                cells = cbits(i, h - 3) + [(last >> k) & 1 for k in range(3)]
                if not valid(i, cells): continue
                key = (i, h % 10, last); seen = {}; ii, cc = i, cells; t = 0
                while True:
                    hh = len(cc)
                    if hh < 6: drift[key] = ('fell to the bottom', t); break
                    if cc[:hh - 3] != cbits(ii, hh - 3): closed = False; drift[key] = ('left the W pattern', t); break
                    st = (ii, hh % 10, cc[-3] + 2 * cc[-2] + 4 * cc[-1])
                    if st in seen:
                        t0, h0 = seen[st]; drift[key] = (hh - h0, t - t0); break
                    seen[st] = (t, hh); ii, cc, adv = wall_tick(ii, cc); t += 1
                    if t > 5000: drift[key] = ('no repeat', t); break
    print("zero above the W pattern: classes", len(drift), "| regime closed:", closed)
    print("net change of its height per cycle -> classes:", dict(Counter(str(v[0]) for v in drift.values())))
    print("cycle lengths:", dict(Counter(v[1] for v in drift.values() if isinstance(v[0], int))))
    random.seed(12); res = Counter(); maxgain = 0
    for _ in range(4000):
        i = random.randrange(6); h = random.randrange(6, 120)
        off = 0 if i % 2 else 1
        if h % 2 != off: h += 1
        cells = [1 if (j % 2) == off else random.randrange(2) for j in range(h)]
        h0 = h; ii, cc = i, cells
        for t in range(40 * h0 + 400):
            ii, cc, adv = wall_tick(ii, cc)
            maxgain = max(maxgain, len(cc) - h0)
            if len(cc) < 3: break
        res['fell to the bottom' if len(cc) < 3 else f'height {len(cc)} after {40*h0+400} ticks'] += 1
    print("random lower parts:", dict(list(res.most_common(6))), "| largest height gain", maxgain)


def step_composites(paths):
    def prod(M, w):
        out = None
        for ch in w: out = M[ch] if out is None else mm(out, M[ch])
        return out
    def run(s, bits):
        out = ''
        for b in bits:
            n, o = NX[(s, b)]; out += o; s = n
        return out + s
    def status(M, lhs, rhs):
        a, b = prod(M, lhs), prod(M, rhs); D = len(a)
        weak = all(ge(a[i][j], b[i][j]) for i in range(D) for j in range(D))
        strict = all(gt(a[i][j], b[i][j]) for i in range(D) for j in range(D))
        return weak, strict
    for f in paths:
        M = json.load(open(f))["M"]
        print(f)
        for lhs in ("B001", "B000"):
            rhs = run(lhs[0], lhs[1:]); print("  ", lhs, "->", rhs, "weak, strict =", status(M, lhs, rhs))
        for n in (1, 2, 3, 4):
            st = []
            for s in "ABC":
                for bits in itertools.product("01", repeat=n):
                    lhs = s + ''.join(bits); rhs = run(s, bits); w, x = status(M, lhs, rhs)
                    assert w
                    if x: st.append(lhs + "->" + rhs)
            print(f"   strict composites with {n} tape letters:", st)


if __name__ == "__main__":
    step = sys.argv[1] if len(sys.argv) > 1 else ""
    if step == "view":
        view(int(sys.argv[2]), eval(sys.argv[3], {"__builtins__": {}}), int(sys.argv[4]) if len(sys.argv) > 4 else 80)
    elif step == "crystal": step_crystal()
    elif step == "grow": step_grow()
    elif step == "classes": step_classes()
    elif step == "sweep": step_sweep()
    elif step == "wall": step_wall()
    elif step == "composites": step_composites(sys.argv[2:])
    else: print(__doc__)
