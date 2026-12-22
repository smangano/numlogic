"""Checks of Codex's hand arguments for 14252, 9450 and 10134
(notes/three-table-arguments.md, board 2026-12-22 07:44 and 07:48 UTC).

Run: python3 -B claude/review/checks/three_tables.py
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step


def raw(T, x):
    """Whole output T(x): every emission including the first, flush included."""
    q = i = y = 0
    while x >> i or i < x.bit_length() + 6:
        q, o = T[q, (x >> i) & 1]
        y |= o << i
        i += 1
    return y


def alt01(y):
    """Word in (01)* in scan order: even length, bit i equals i mod 2."""
    L = y.bit_length()
    return L % 2 == 0 and all((y >> i & 1) == (i & 1) for i in range(L))


def alternating(y):
    return all((y >> i & 1) != (y >> (i + 1) & 1) for i in range(y.bit_length() - 1))


def altword(L):
    """The canonical alternating word of length L (top bit 1)."""
    return sum(1 << i for i in range(L - 1, -1, -2))


def alternating_machines(N):
    rule = {14252: {0: 1, 1: -1, 2: -1, 3: 1}, 9450: {0: -1, 1: 1, 2: 1, 3: -1}}
    for code in (14252, 9450):
        T = dec(code, 3)
        assert all(raw(T, x) >> 1 == step(T, 3, x) for x in range(1 << 12))
        bad_tail = bad_claim = 0
        slow = 0
        for x in range(1 << N):
            n = x.bit_length()
            orb = [x]
            for _ in range(n + 3):
                orb.append(step(T, 3, orb[-1]))
            bad_tail += not alt01(orb[n])
            bad_claim += orb[n + 3] != orb[n + 1]
            # the induction step, at every tick: positions >= n - t form (01)*
            for t in range(n + 1):
                if not alt01(orb[t] >> (n - t)) or (t < n and not orb[t] >> (n - t - 1) & 1):
                    bad_tail += 1
        Lbad = []
        for L in range(0, 400):
            y = step(T, 3, altword(L))
            want = (1 if code == 14252 else 0) if L == 0 else L + rule[code][L % 4]
            if y != altword(want):
                Lbad.append(L)
        print("%5d: below 2^%d, ticks where the part above the original top is not (01)*: %d; "
              "F^(n+3) != F^(n+1): %d; alternating lengths 0..399 breaking the +-1 rule: %s"
              % (code, N, bad_tail, bad_claim, Lbad))


# ---- 10134 ----------------------------------------------------------------

def tokens(y):
    """Parse a raw output, low bit first, into Z / A (101) / B (111)."""
    out, i = [], 0
    while y >> i:
        if not y >> i & 1:
            out.append("Z"); i += 1
        else:
            b, c = y >> (i + 1) & 1, y >> (i + 2) & 1
            if not c:
                return None
            out.append("B" if b else "A"); i += 3
    return out


RETILE = {
    ("p", "Z"): (["Z"], "p"), ("p", "A"): (["B"], "p"), ("p", "B"): (["A"], "p"),
    ("q", "Z"): ([], "s"), ("q", "A"): (["A"], "q"), ("q", "B"): (["A"], "q"),
    ("r", "Z"): (["A"], "p"), ("r", "A"): (["A", "Z"], "q"), ("r", "B"): (["A"], "r"),
    ("s", "Z"): (["B"], "p"), ("s", "A"): (["B", "Z"], "q"), ("s", "B"): (["B"], "r"),
}
FLUSH = {"p": [], "q": ["B"], "r": ["A"], "s": ["B"]}


def retile(tok, used):
    if not tok:
        return []
    head, rest = tok[0], tok[1:]
    out, st = ([], "p") if head == "Z" else (["Z"], "q") if head == "A" else ([], "r")
    for t in rest:
        used.add((st, t))
        o, st = RETILE[st, t]
        out += o
    out += FLUSH[st]
    while out and out[-1] == "Z":
        out.pop()
    return out


def zrun(tok):
    best = cur = 0
    for t in tok:
        cur = cur + 1 if t == "Z" else 0
        best = max(best, cur)
    return best


def machine_10134(N):
    T = dec(10134, 3)
    used = set()
    unparsed = mism = 0
    first = None
    for x in range(1 << N):
        tx = tokens(raw(T, x))
        if tx is None:
            unparsed += 1; continue
        if x:
            assert tx[-1] != "Z"
        tf = tokens(raw(T, step(T, 3, x)))
        if tf != retile(tx, used):
            mism += 1
            first = first if first is not None else x
    print("10134: below 2^%d, raw outputs that do not parse into Z/A/B: %d; "
          "T(F(x)) differs from the retile table: %d (first %s); (pending, token) pairs exercised: %d of 12"
          % (N, unparsed, mism, first, len(used)))
    badN = badZ = badW = 0
    worst = 0
    for x in range(1, 1 << min(N, 14)):
        t0 = tokens(raw(T, x))
        n0 = sum(t != "Z" for t in t0)
        m0 = max(1, zrun(t0))
        y = x
        for _ in range(80):
            y = step(T, 3, y)
            ty = tokens(raw(T, y))
            n1 = sum(t != "Z" for t in ty)
            badN += n1 != n0
            badZ += zrun(ty) > m0
            badW += raw(T, y).bit_length() > n0 * (3 + m0)
            worst = max(worst, zrun(ty) - m0)
    print("10134: below 2^%d over 80 ticks: triple count changes %d, Z run above max(1, initial) %d (worst excess %d), "
          "width above N(3+M) %d" % (min(N, 14), badN, badZ, worst, badW))


if __name__ == "__main__":
    alternating_machines(15)
    machine_10134(18)
