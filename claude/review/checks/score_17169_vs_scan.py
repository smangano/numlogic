"""Price conversion check for PR 18 (board 2026-12-20 18:09 UTC).

Compares the scan cost that claude/machines/audit_17169.py feeds into the
Lean certificate with the ordinary window score P written in
notes/17169-weighted.md (implemented independently in score_17169_check.py).

Run from the root of a PR 18 checkout (branch codex/17169-weighted), e.g.
  git worktree add /tmp/p18 origin/codex/17169-weighted && cd /tmp/p18
  PYTHONPATH=claude/machines python3 -B /path/to/numlogic/claude/review/checks/score_17169_vs_scan.py
Result at 9bd8007: 0 mismatches over all y < 2^18 and 50,000 random words.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_17169 as A  # noqa: E402  (from the PR 18 checkout)
from score_17169_check import P  # noqa: E402

code, j, k, n, w, first, last = A.rule()
m = len(w)


def advance(state, b):
    v = 2 * state + b
    return (v if v < m else m + v % m,
            w[v % m] + (first[v % m] if first and m <= v < 2 * m else 0))


def cost(x, state=1):
    """Same scan as cost.certificate's inner cost(), from the root sentinel 1."""
    total = 0
    while x:
        state, charge = advance(state, x % 2)
        total += charge
        x //= 2
    return total + (last[state % m] if last else 0)


bad = [y for y in range(1 << 18) if cost(y) != P(y)]
r = random.Random(5)
bad += [y for y in (r.getrandbits(r.randrange(5, 300)) for _ in range(50000)) if cost(y) != P(y)]
print("scan cost vs note window score: %d mismatches over 2^18 + 50000 random" % len(bad), bad[:10])
