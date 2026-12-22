"""Period-three stretches in the reachable (padded) state lists of 14247,
past width 18 (board 2026-12-22 13:43 and 13:47 UTC, PR 37).  Finite."""
import sys, re, time as clock
sys.path.insert(0, "claude/machines")
from show import dec

T = dec(14247, 3)
NX = {(q, b): "ABC"[T["ABC".index(q), b][0]] for q in "ABC" for b in (0, 1)}
OUT = {(q, b): T["ABC".index(q), b][1] for q in "ABC" for b in (0, 1)}
LAST = {b: "ABC"[T[0, b][0]] for b in (0, 1)}


def extend(s, b):
    out = []
    for q in s:
        out.append(NX[q, b]); b = OUT[q, b]
    out.append(LAST[b])
    return "".join(out)


TRIPLES = [a + b + c for a in "ABC" for b in "ABC" for c in "ABC" if not a == b == c]
P3 = re.compile(r"(?=((...)\2+.?.?))")


def longest_p3(s):
    """Longest stretch with period three that is not constant."""
    best = 0
    for i in range(len(s) - 5):
        j = i + 3
        while j < len(s) and s[j] == s[j - 3]: j += 1
        if j - i >= 6 and len(set(s[i:i + 3])) > 1: best = max(best, j - i)
    return best


def main(N):
    S = {""}
    t0 = clock.time()
    print("n lists longest-nonconstant-period-3 max-copies-of-BCC triples-tripled example")
    for n in range(1, N + 1):
        S = {extend(s, b) for s in S for b in (0, 1)}
        if n < 14 and n not in (8, 12): continue
        best, ex, bcc, tripled = 0, "", 0, set()
        for s in S:
            v = longest_p3(s)
            if v > best: best, ex = v, s
            k = 0
            while "BCC" * (k + 1) in s: k += 1
            bcc = max(bcc, k)
            if v >= 9:
                for t in TRIPLES:
                    if t * 3 in s: tripled.add(t)
        print(n, len(S), best, bcc, sorted(tripled), ex, "%.0fs" % (clock.time() - t0), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 30)
