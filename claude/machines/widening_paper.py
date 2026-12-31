"""widening_paper.py - recompute the counts quoted in paper/three-states-widen.tex.

  python3 claude/machines/widening_paper.py counts   the 4,176 three-state tables by widening, status and proof class
  python3 claude/machines/widening_paper.py two      the 72 two-state tables: no widening, limit behaviour to 14 bits
  python3 claude/machines/widening_paper.py rise K   exact largest rise over k ticks, k = 1..K, for the 13 and the 9
  python3 claude/machines/widening_paper.py runs     escaping tables: an orbit that widens on every tick (seeds < 256)
  python3 claude/machines/widening_paper.py head N   315 and 28706 from the start 0^N 11001

Everything here is an exact enumeration or a finite search; nothing is a proof.
"""
import os, re, sys
from collections import Counter, defaultdict
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
from payback import dec, canonical, roles, verdict

GROWERS = {1611, 20358, 28707, 11286, 23643, 28724}
COPYFLIP = {1494, 14031, 18015}
EARLIER = {9270, 18021, 14247, 6045, 25569, 40584, 29132}
UNSETTLED = [13815, 40374, 315, 28706, 5022, 17169, 28935, 5016, 16953, 21159, 5829, 25563, 32808]

def finitary(T, n):
    for q in range(n):
        s = q
        for _ in range(n): s = T[s, 0][0]
        for _ in range(n):
            if T[s, 0][1]: return False
            s = T[s, 0][0]
    return True

def tick(T, x, n=3):
    s = 0; y = 0; i = 0
    while x >> i:
        s, o = T[s, (x >> i) & 1]; y |= o << i; i += 1
    for _ in range(n):
        s, o = T[s, 0]; y |= o << i; i += 1
    return y >> 1

def tables(n):
    for code in range((2*n)**(2*n)):
        T = dec(code, n)
        if canonical(T, n) and finitary(T, n): yield code, T

def lean_depths():
    src = open(os.path.join(here, "..", "..", "lean", "SmallMachinePaybackCases.lean")).read()
    out = {}
    for d in range(1, 6):
        blk = src.split("def depth%d " % d)[1].split("theorem checked%d" % d)[0]
        for m in re.finditer(r"^\s*\((\d+), \[", blk, re.M): out[int(m.group(1))] = d
    return out

def counts():
    non = {int(l.split()[0]) for l in open(os.path.join(here, "d3.txt"))}
    ramp = {int(l.split()[0]) for l in open(os.path.join(here, "ramp_certificates.txt"))}
    lean = lean_depths()
    tot = 0; kind = Counter(); cls = Counter(); pat = defaultdict(Counter); onetick = 0
    for code, T in tables(3):
        tot += 1
        r = roles(T)
        widest = max(tick(T, x).bit_length() - x.bit_length() for x in range(1, 1 << 11))
        if r is None:
            assert widest <= 0 and tick(T, 0) == 0; kind["never widens"] += 1; continue
        q, b, c = r; name = {q: "q", b: "b", c: "c"}
        p = "".join(name[T[s, 1][0]] for s in (q, b, c))
        if "q" not in p:
            assert widest <= 0 and tick(T, 0) > 0 and lean[code] == 1
            kind["widens only the input 0"] += 1; continue
        assert widest == 1
        kind["widens some nonzero input"] += 1
        st = "open" if code in GROWERS | COPYFLIP else "escapes" if code in non else "cycles"
        pat[p][st] += 1
        if st != "cycles": cls[st] += 1; assert not verdict(T)[0]; continue
        if verdict(T)[0]: onetick += 1
        if code in lean: cls["cycles, stack of %d in Lean" % lean[code]] += 1
        elif code in ramp: cls["cycles, certified climb"] += 1
        elif code in EARLIER: cls["cycles, bounded by an earlier proof"] += 1
        else: assert code in UNSETTLED; cls["cycles, rise not settled"] += 1
    print(tot, "tables")
    for k, v in kind.items(): print("%6d  %s" % (v, k))
    print()
    for k in sorted(cls): print("%6d  %s" % (cls[k], k))
    print("%6d  cycling tables pass the one-tick payback test" % onetick)
    print()
    for p in sorted(pat): print(p, dict(pat[p]))

def two():
    B = 14; n = 0; res = Counter()
    for code, T in tables(2):
        n += 1
        f = [tick(T, x, 2) for x in range(1 << B)]
        narrow = all(f[x].bit_length() <= x.bit_length() for x in range(1 << B))
        assert narrow                      # so every orbit stays below 2^B
        g = f
        for _ in range(B): g = [g[v] for v in g]          # g = f^(2^B): every value is on a cycle
        per = 1
        for a in set(g):
            b = f[a]; k = 1
            while b != a: b = f[b]; k += 1
            per = max(per, k)
        res["fixed points only" if per == 1 else "longest cycle %d" % per] += 1
    print(n, "two-state tables, none widens an input below 2^%d" % B)
    for k, v in res.items(): print(v, k)

def rise(T, k):
    """Largest width(F^k x) - width(x) over nonzero x, by a search over a stack of k scans."""
    def feed(st, act, bit):
        st = list(st); cur = bit
        for m in range(k):
            q, o = T[st[m], cur]; st[m] = q
            if act <= m: return tuple(st), m + 1, None
            cur = o
        return tuple(st), act, cur
    memo = {}
    def top(st, act):
        if (st, act) not in memo:
            last = None; s, a = st, act
            for i in range(1, 3*k + 6):
                s, a, f = feed(s, a, 0)
                if f == 1: last = i
            memo[st, act] = (last - k) if last is not None else -99
        return memo[st, act]
    start = ((0,)*k, 0); seen = {start}; todo = [start]; best = -99
    while todo:
        st, act = todo.pop()
        for bit in (0, 1):
            nd = feed(st, act, bit)[:2]
            if bit: best = max(best, top(*nd))
            if nd not in seen: seen.add(nd); todo.append(nd)
    return best

def rises(K):
    for code in UNSETTLED + sorted(COPYFLIP) + sorted(GROWERS):
        print(code, [rise(dec(code), k) for k in range(1, K + 1)], flush=True)

def runs():
    non = {int(l.split()[0]) for l in open(os.path.join(here, "d3.txt"))}
    every = never = 0
    for code in sorted(non - GROWERS):
        T = dec(code); best = 2
        for x in range(1, 256):
            y = x; ws = []
            for t in range(160):
                ws.append(y.bit_length()); y = tick(T, y)
                if y == 0: break
            else:
                d = [ws[i+1] - ws[i] for i in range(60, 159)]
                if all(v == 1 for v in d): best = 0; break
                if all(v >= 0 for v in d) and sum(d) > 0: best = min(best, 1)
        every += best == 0; never += best == 1
    print(len(non - GROWERS), "escaping tables;", every, "widen on every tick from tick 60 to 160 for some seed below 256;",
          never, "more have such an orbit that never shrinks")

def head(N):
    for code in (315, 28706):
        T = dec(code); x = int("10011", 2) << N; w0 = x.bit_length(); best = w0; ws = [w0]
        for t in range(40 * N):
            x = tick(T, x); ws.append(x.bit_length()); best = max(best, ws[-1])
        print(code, "start width", w0, "largest width", best, "rise", best - w0,
              "widths at ticks 0,6,..,60:", ws[0:61:6])

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "counts"
    if cmd == "counts": counts()
    elif cmd == "two": two()
    elif cmd == "rise": rises(int(sys.argv[2]) if len(sys.argv) > 2 else 9)
    elif cmd == "runs": runs()
    elif cmd == "head": head(int(sys.argv[2]) if len(sys.argv) > 2 else 384)
