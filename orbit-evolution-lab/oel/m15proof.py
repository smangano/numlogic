"""Private referee. Candidate programs supply only nonnegative integers.

This module is never a source of training signals. A failed price check
does not disclose any offending row or the dimensions of the target.
"""
from itertools import product
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
KEYS = tuple(product(range(2), range(6), range(10), range(2)))


def project(table, period):
    # Evaluate a proposed periodic function on representatives. Missing
    # cells cost zero. Lean checks ALL edges, including unobserved ones.
    return [table.get((d, i, r % period, g), 0) for d, i, r, g in KEYS]


def signed_edges():
    """Independent cheap rejection before asking the kernel for a proof."""
    from .m15check import _BLOCKS, _ROWS, _START
    stride, digits = _BLOCKS["W"]
    for d, i, r, g in KEYS:
        if (i + r) % 2 != 1:
            continue
        word = digits[i] + 32 * digits[(i + stride) % 6]
        state = _START[i]
        for j in range(r):
            state = _ROWS[state][(word >> j) & 1][0]
        if g:
            state = 2 if state == 1 else 1
        assert state in (1, 2)
        delta = -1 if state == 2 else 1
        after = 0 if state == 2 else (g if d else 1 - g)
        yield (d, i, r, g), (d, (i + 1) % 6, (r + delta) % 10, after), delta


EDGES = tuple(signed_edges())


def accepts(prices):
    if (type(prices) is not list or len(prices) != len(KEYS) or
            any(type(x) is not int or not 0 <= x < 65536 for x in prices)):
        return False
    p = dict(zip(KEYS, prices))
    return all(p[u] >= p[v] + delta for u, v, delta in EDGES)


def source(prices):
    """No evaluation of user-generated strings. Prices are checked integers."""
    if not accepts(prices):
        raise ValueError("price certificate rejected")
    packed = sum(x << (16 * j) for j, x in enumerate(prices))
    return f"""import M15Price

namespace M15Submission

def price : M15.Price := fun d i r g =>
  let j := ((d.val * 6 + i.val) * 10 + r.val) * 2 + g.val
  ({packed} >>> (16 * j)) % 65536

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem closed : M15.NoInfiniteRemovals :=
  M15.verify price (by decide +kernel)

#print axioms closed
end M15Submission
"""


def kernel(prices):
    env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
    p = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
                       env=env, text=True, input=source(prices),
                       capture_output=True, timeout=25)
    result = p.stdout + p.stderr
    match = re.search(r"'M15Submission.closed' depends on axioms:\s*\[([^]]*)\]", result)
    if (p.returncode or not match or
            not set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}):
        raise RuntimeError(f"Lean verification failed: {result[-800:]}")
    return result.strip()
