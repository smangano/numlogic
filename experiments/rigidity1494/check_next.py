"""Independently replay Claude's depth-15 exclusions (08d1034, 4b97b87).

Python 3.10+ and the Z3 executable on PATH. Run without arguments for
both state budgets. A full certificate with m states would supply a
depth-15 first-arrival word with record gaps of at most floor(3m/2)-2
and a deterministic coloring with m-1 colors. This replay uses the
arithmetic scanner on all 32,768 low endings. It needs neither Claude's
DFA nor the C++ enumerator. The two published logs are comparison data
only. No solver timeout or independent length cutoff is used.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import subprocess

from check_eleven import find_clique
from free_bit import scan
from symbolic_cuts import raw_filter

LOGS = Path(__file__).resolve().parents[2] / "claude/review/checks/rigidity/cheapest"
DEPTH = 15


def z3_check(w, allowed, edges, clique):
    """Colors are four-bit vectors. Test equal-successor implications directly.

    Relabel any coloring so the found clique has colors 0, 1, ... in order.
    A leaf has no successor, even if its color occurs earlier in the path.
    """
    assert len(clique) <= allowed < 16
    lines = ["(set-logic QF_BV)"]
    for i in range(len(w) + 1):
        lines += [f"(declare-const q{i} (_ BitVec 4))", f"(assert (bvult q{i} #x{allowed:x}))"]
    for i, j in edges:
        lines.append(f"(assert (distinct q{i} q{j}))")
    for q, i in enumerate(clique):
        lines.append(f"(assert (= q{i} #x{q:x}))")
    lines.append("(check-sat)")
    for i, j in combinations(range(len(w)), 2):
        if w[i] == w[j] and (i, j) not in edges:
            lines.append(f"(assert (=> (= q{i} q{j}) (= q{i+1} q{j+1})))")
    lines.append("(check-sat)")
    result = subprocess.run(["z3", "-in"], text=True, capture_output=True,
                            input="\n".join(lines), check=True)
    answers = result.stdout.splitlines()
    if len(answers) != 2 or any(a not in ("sat", "unsat") for a in answers):
        raise RuntimeError(f"Unexpected solver result for {w}: {result}")
    return tuple(a == "sat" for a in answers)


def expected(colors):
    lines = (LOGS / f"rung{colors+2}-depth15.txt").read_text().splitlines()
    rows = {}
    for line in lines[3:]:
        m = re.fullmatch(
            r"([0123]+) depth 15 length (\d+) edges (\d+) clique (\d+) "
            rf"\| {colors} colours: plain (True|False) \| deterministic (True|False)", line)
        assert m, line
        word, length, edges, size, plain, det = m.groups()
        assert int(length) == len(word) and word not in rows
        rows[word] = int(edges), int(size), plain == "True", det == "True"
    return rows


def replay(run, gap, colors, *, depth=DEPTH):
    target = 1 << depth
    counts = Counter()
    candidates = {}

    def visit(w, x, h, clock):
        # h is the next record threshold. A crossing at the deadline
        # resets the clock. A return to zero does not reset anything.
        f = run(w)
        if not f[-1]:
            counts["invalid"] += 1
            return
        counts["visited"] += 1
        if counts["visited"] % 5000 == 0:
            print(f"gap {gap} visited {counts['visited']}, {len(candidates)} candidates", flush=True)
        if h <= target and not clock:
            counts["expired"] += 1
            return
        if h > target:
            counts["complete"] += 1
        b = run(w, True)
        clique = find_clique(f, b, colors+1)
        if clique:
            assert len(set(clique)) == colors+1
            assert all(not (f[i] & b[j] and f[j] & b[i]) for i, j in combinations(clique, 2))
            counts["clique"] += 1
            return
        if h > target:
            assert len(w) <= 1 + depth*gap and w not in candidates
            edges = {(i, j) for i, j in combinations(range(len(w)+1), 2)
                     if not (f[i] & b[j] and f[j] & b[i])}
            # The first unsuccessful larger test and a witnessed smaller
            # clique give the exact clique number for this complete word.
            for size in range(colors, 0, -1):
                clique = find_clique(f, b, size)
                if clique:
                    break
            assert clique and len(set(clique)) == size
            assert all((i, j) in edges for i, j in combinations(sorted(clique), 2))
            plain, det = z3_check(w, colors, edges, clique)
            candidates[w] = len(edges), size, plain, det
            return
        counts["fork"] += 1
        for bit in (0, 1):
            y = scan(bit, x) // 2
            visit(w + str(2 * (x % 2) + bit), y,
                  2*h if y >= h else h, gap if y >= h else clock-1)

    # Count the empty starting point as in the C++ run. Both replays
    # skip only the initial zero waits before the first departure.
    assert scan(0, 0) // 2 == 0 and scan(1, 0) // 2 == 1
    visit("1", 1, 2, gap)
    assert counts["visited"] + counts["invalid"] == 2 * counts["fork"] + 1
    total = counts["visited"] + 1
    print(f"gap {gap}, {colors} colors, {total} live nodes including the empty word")
    print(counts, flush=True)
    print(f"{len(candidates)} candidates, {sum(v[2] for v in candidates.values())} plain, "
          f"{sum(v[3] for v in candidates.values())} deterministic", flush=True)
    return total, counts["complete"], candidates


def compare(run, gap, colors):
    total, complete, candidates = replay(run, gap, colors)
    assert candidates == expected(colors)
    verdicts = Counter((plain, det) for _, _, plain, det in candidates.values())
    return total, complete, verdicts


def main():
    run = raw_filter(DEPTH)
    assert compare(run, 17, 12) == (29074, 46, {(False, False): 19, (True, False): 18})
    assert compare(run, 19, 13) == (87661, 142, {(False, False): 59, (True, False): 65})
    print("All 161 cases match. Neither budget permits a deterministic coloring.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enforce all the checks.")
    main()
