"""Check the Lean search tree and color proofs for the sixteen-state bound.

Run without arguments to compare all generated modules byte for byte or
pass --write to regenerate. The tree uses the packed depth-16 filter.
The color proof search uses raw low endings and the C++17 helper from
derive_cuts.py. Lean checks both against the actual lift condition.
"""

import argparse
from itertools import combinations
from pathlib import Path

from blind15 import SIXTEEN, generate_tables
import color15
from derive_cuts import certificates, edges, size
import fifteen
from free_bit import scan
from symbolic_cuts import raw_filter


def restart(word):
    row, start = 0, 0
    for i, tag in enumerate(map(int, word), 1):
        assert tag // 2 == row % 2
        row = scan(tag % 2, row) // 2
        if not row:
            start = i
    return word[start:]


def diagnostics(words, run):
    """Check the coverage statistics and the worked example in the notes."""
    comparison = Path(__file__).resolve().parents[2] / "results/rigidity1494/depth16.tsv"
    paths = [s.split()[0] for s in comparison.read_text().splitlines()[1:]]
    assert len(paths) == len(set(paths)) == 149
    positive = set(map(restart, paths))
    assert len(positive) == 49
    assert all(any(b in w for b in words) for w in positive)
    print(f"All {len(paths)} paths covered by {len(words)} blocks after restart.")

    w = words[18]
    assert w in paths and w[14:18] == w[53:57] == "2303"
    conflicts = edges(w, run)
    assert len(conflicts) == 2294
    separate = [0,11,12,14,35,36,40,51,53,54,55,56,72,73,75]
    assert set(combinations(separate, 2)) - conflicts == {(14,53)}
    joined = [[i] for i in (0,1,11,12,36,40,46,47,72,75)]
    joined += [[14+t,53+t] for t in range(5)]
    assert len(joined) == len(separate) == SIXTEEN.colors + 1
    for left, right in combinations(joined, 2):
        assert any((min(a,b),max(a,b)) in conflicts for a in left for b in right)
    assert (1,53) in conflicts and (1,14) not in conflicts


def generate(write):
    inst = SIXTEEN
    words = tuple(Path(__file__).with_name("blocks16.txt").read_text().splitlines())
    table = generate_tables(inst, write)
    root = fifteen.search(inst, words, table)
    for name, text in fifteen.modules(root, inst, words, groups_count=16):
        fifteen.output(name, text, write)

    run = raw_filter(inst.depth)
    data = certificates(words, run=run, target=inst.colors+1)
    sizes = [size(p) for _, p in data]
    print(len(words), "blocks,", sum(sizes), "terminal contradictions, largest", max(sizes))
    color15.statistics(data)
    for name, text in color15.modules(data, run, inst, words, group_count=16):
        fifteen.output(name, text, write)
    diagnostics(words, run)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for the generation checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    generate(parser.parse_args().write)
