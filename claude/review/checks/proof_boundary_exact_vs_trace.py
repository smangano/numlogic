"""Exact source check versus the 7-tick trace test for the M9 width-proof boundary
(orbit-lab/PROOF-BOUNDARY.md on branch M9, board 2026-12-20 14:15).

Run from a checkout of the M9 branch (commit 3817486 or later), repository root:
    python3 -B claude/review/checks/proof_boundary_exact_vs_trace.py

1. Confirms on the 174 cycling tables that the archived bounded width class
   (0 <= j <= 3, 1 <= k <= 4, 0 <= b <= 6) equals W(3,3,6) or W(3,4,6), using the
   archived exact checker claude/machines/prove.py:certify.
2. Times that exact check against Codex's trace test (up to 4,096 starts x 7 ticks).
3. Applies the exact check to the 33 unresolved tables.
"""
import importlib.util
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "claude" / "machines"))
from show import dec  # noqa: E402
from prove import certify  # noqa: E402

spec = importlib.util.spec_from_file_location("audit", ROOT / "experiments" / "SmallMachineWidthAudit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def main():
    yes, no, unresolved = audit.groups()
    codes = sorted(yes | no)
    t0 = time.time()
    exact = {c: certify(dec(c, 3), 3, 3, 3, 6) or certify(dec(c, 3), 3, 3, 4, 6) for c in codes}
    t1 = time.time()
    print("exact two-alternative check on %d tables: %.2f s; agrees with the archive on all: %s" % (
        len(codes), t1 - t0, all(exact[c] == (c in yes) for c in codes)))
    full = {c: any(certify(dec(c, 3), 3, j, k, b) for j in range(4) for k in range(1, 5) for b in range(7))
            for c in codes}
    print("full class equals the two alternatives on all %d: %s (%.1f s)" % (
        len(codes), all(full[c] == exact[c] for c in codes), time.time() - t1))
    un = [c for c in sorted(unresolved) if certify(dec(c, 3), 3, 3, 3, 6) or certify(dec(c, 3), 3, 3, 4, 6)]
    print("unresolved tables inside the class by the exact check: %d of %d" % (len(un), len(unresolved)))
    t0 = time.time()
    for c in codes:
        audit.counterexamples(c)
    print("trace test on %d tables: %.2f s" % (len(codes), time.time() - t0))


if __name__ == "__main__":
    main()
