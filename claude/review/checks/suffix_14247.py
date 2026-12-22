"""Suffix closure of the reachable (padded) state lists of 14247, the
shortest unreachable suffix of each counterexample on the board, and
whether a reachable suffix rescues the pooled five-letter test
(board 2026-12-22 14:01 UTC).  Finite ranges only."""
import sys
sys.path.insert(0, "claude/review/checks")
from periods_14247 import extend
from lists_14247 import stack, time

enc = lambda w: tuple("ABC".index(c) for c in w)
K = 5


def main():
    R = {0: {""}}
    for n in range(1, 25):
        R[n] = {extend(s, b) for s in R[n - 1] for b in (0, 1)}
    print("unreachable suffixes of reachable lists, n <= 24:",
          sum(s[k:] not in R[n - k] for n in range(1, 25) for s in R[n] for k in range(1, n)))
    print("unreachable prefixes of reachable lists, n <= 19:",
          sum(s[:k] not in R[k] for n in range(1, 20) for s in R[n] for k in range(1, n)))
    for m in (1, 2, 3):
        print("reachable lists of length", m, sorted(R[m]))
    for name, w in (("period 3, k=4", "BCC" * 4 + "BC"), ("period 3, k=9", "BCC" * 9 + "BC"),
                    ("width 8", "CBCCBCCC"), ("period 10", "BCCBCCCCCC" * 2 + "BCC")):
        m = next(m for m in range(1, len(w) + 1) if w[-m:] not in R[m])
        print(name, w, "shortest unreachable suffix:", w[-m:])
    allowed = set(s[i:i + K] for n in range(K, 23) for s in R[n] for i in range(n - K + 1))
    for k in (4, 8, 16, 32):
        w0 = "BCC" * k
        c = [w0 + s for s in R[8]
             if all((w0 + s)[i:i + K] in allowed for i in range(len(w0) - 4, len(w0)))]
        e, w = max((time(stack(enc(w))) - (len(w) + 3), w) for w in c)
        print("(BCC)^%d + reachable 8-suffix: %d candidates, worst excess %d, tail %s" % (k, len(c), e, w[-8:]))


if __name__ == "__main__":
    main()
