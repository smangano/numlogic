"""Reproduce Claude's depth-15 search (4931057) using arithmetic and Z3.

Start immediately after the first departure from zero. Keep all later
returns. Test the two possible controls until a deadline expires, a
prefix fails the lift or clique check, or the target has been reached.
No minimized DFA or C++ enumeration tables are used. Python 3.10+,
with the z3 executable on PATH. This is a computational check only.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path

from check_eleven import find_clique
from deterministic_cuts import SUFFIX, z3_check
from free_bit import scan
from symbolic_cuts import raw_filter


def main():
    counts = Counter()
    leaves = []
    run = raw_filter(15)

    def replay(w, x, h, clock):
        # h is the next threshold. A last-tick crossing resets the clock.
        f = run(w)
        if not f[-1]:
            counts["invalid"] += 1
            return
        counts["visited"] += 1
        if h <= 32768 and not clock:
            counts["expired"] += 1
            return
        b = run(w, True)
        cuts = find_clique(f, b, 12)
        if cuts:
            # Check all 66 forbidden crossings before closing this prefix.
            assert len(set(cuts)) == 12
            assert all(not (f[i] & b[j] and f[j] & b[i]) for i, j in combinations(cuts, 2))
            counts["clique"] += 1
            return
        if h > 32768:
            counts["candidate"] += 1
            edges = sum(
                not (f[i] & b[j] and f[j] & b[i]) for i, j in combinations(range(len(f)), 2)
            )
            verdict = z3_check(w, f, b)
            print(len(w), edges, verdict, w, flush=True)
            leaves.append((len(w), edges, verdict, w))
            return
        counts["fork"] += 1
        for bit in (0, 1):
            y = scan(bit, x) // 2
            replay(
                w + str(2 * (x % 2) + bit),
                y,
                2 * h if y >= h else h,
                16 if y >= h else clock - 1,
            )

    replay("1", 1, 2, 16)
    print(counts, "nodes incl empty:", counts["visited"] + 1, flush=True)
    assert counts["visited"] + 1 == 13549 and len(leaves) == 8
    log = (
        Path(__file__).resolve().parents[2]
        / "claude/review/checks/rigidity/cheapest/results.txt"
    ).read_text()
    rows = [
        tuple(map(int, r.split())) for r in log.split("depth 15: 8 words")[1].splitlines()[1:9]
    ]
    assert sorted(row[:2] for row in leaves) == sorted(row[:2] for row in rows)
    assert all(v in (["sat", "unsat"], ["unsat", "unsat"]) for _, _, v, _ in leaves)
    assert {w for _, _, v, w in leaves if v[0] == "sat"} == {
        p + SUFFIX + "3000" for p in ("", "122", "130122")
    }
    print("All eight matched, no deterministic eleven-color assignment.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check all the witnesses.")
    main()
