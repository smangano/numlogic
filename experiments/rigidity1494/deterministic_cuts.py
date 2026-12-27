"""Three fixed depth-15 examples. Python 3.10+, no SAT solver.

Apply Heule and Verwer's equal-successor rule to cuts of one word
at a time. A label is the pair of parity and control encoded in 0..3.
There is no outgoing label at the final cut. This does not enumerate
other words or require a common transition function across samples.
"""
from itertools import combinations
from pathlib import Path

from free_bit import scan
from symbolic_cuts import raw_filter
from twelve import SUFFIX


def solve(edges, word, deterministic):
    """Backtrack over cut colors in order of first use in the search."""
    def visit(colors, used, transitions):
        if len(colors) == len(edges):
            return [colors[i] for i in range(len(edges))]

        # All unseen colors are interchangeable. Try just the next one.
        palette = set(range(min(used + 1, 11)))

        def choices(i):
            forbidden = {colors[j] for j in edges[i] if j in colors}
            options = palette - forbidden
            if deterministic:
                if i - 1 in colors:
                    key = colors[i-1], word[i-1]
                    if key in transitions:
                        options &= {transitions[key]}
                if i + 1 in colors:
                    target = colors[i+1]
                    options = {q for q in options if transitions.get((q, word[i]), target) == target}
            return len(options), -len(forbidden), -len(edges[i]), i, options

        *_, i, options = min(choices(j) for j in range(len(edges)) if j not in colors)
        for q in sorted(options):
            new = {**colors, i: q}
            table = transitions.copy()
            # Both newly completed edges may use the very same key.
            if deterministic:
                for j in (i-1, i):
                    if j in new and j+1 in new:
                        if table.setdefault((new[j], word[j]), new[j+1]) != new[j+1]:
                            break
                else:
                    result = visit(new, max(used, q+1), table)
                    if result is not None:
                        return result
                continue
            result = visit(new, max(used, q+1), table)
            if result is not None:
                return result
        return None

    return visit({}, 0, {})


def main():
    root = Path(__file__).resolve().parents[2]
    log = root / "claude/review/checks/rigidity/cheapest/results.txt"
    block = log.read_text().split("-- ALLW=1 cheapest_all filter_15.txt 15 14 211")[1]
    words = [line.split()[1] for line in block.split("-- chrom_word")[0].splitlines()
             if line.startswith("W ")]
    assert sorted(words, key=len) == [p + SUFFIX + "3000" for p in ("", "122", "130122")]
    run = raw_filter(15)
    for word in sorted(words, key=len):
        x, high, clock = 0, 0, 0
        for t in map(int, word):
            assert t // 2 == x % 2 and x < 2**15
            x = scan(t % 2, x) // 2
            clock += 1
            assert clock <= 16
            if x.bit_length() > high:
                high, clock = x.bit_length(), 0
        assert x == 59770
        f, b = run(word), run(word, True)
        assert f[-1]
        cuts = range(len(word)+1)
        edges = [{j for j in cuts if not (f[i] & b[j] and f[j] & b[i])} for i in cuts]
        print(f"{len(word)} labels, {sum(map(len, edges))//2} conflicts")
        for det in (False, True):
            c = solve(edges, word, det)
            if c is not None:
                assert len(c) == len(cuts) and set(c) <= set(range(11))
                for i, j in combinations(cuts, 2):
                    if c[i] == c[j]:
                        assert f[i] & b[j] and f[j] & b[i]
                        if det and j < len(word) and word[i] == word[j]:
                            assert c[i+1] == c[j+1]
            print(" deterministic" if det else " unrestricted", "none" if c is None else
                  "".join("0123456789a"[v] for v in c))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to verify the inputs and witnesses.")
    main()
