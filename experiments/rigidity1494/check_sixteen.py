"""Independent arithmetic replay of Claude's depth-16 result (1b0afa8).

Python 3.10+ and Z3 on PATH. Run without -O. The test includes returns
to zero. No minimized automaton, C++ enumerator, SAT clauses or loop
constraints from the original search are used. The saved table is a
sorted transcription of Claude's unaugmented log, with 1 for success
and 0 for failure. It is read only after finishing the scan.

Optionally pass --compare PATH to compare also against the unaugmented
columns in the original r16_M15.verdicts.txt produced by rung16.sh.
"""

import argparse
from pathlib import Path
import re

from check_next import replay
from symbolic_cuts import raw_filter

SAVED = Path(__file__).resolve().parents[2] / "results/rigidity1494/depth16.tsv"


def table(rows):
    data = ["word\tedges\tclique\tplain\tdeterministic"]
    for w, (edges, clique, plain, det) in sorted(rows.items()):
        data.append(f"{w}\t{edges}\t{clique}\t{int(plain)}\t{int(det)}")
    return "\n".join(data) + "\n"


def original(path):
    rows = {}
    for line in path.read_text().splitlines():
        m = re.match(
            r"([0123]+) \| depth 16 powers to 2 length (\d+) edges (\d+) clique (\d+) "
            r"\| 14 colours: plain (True|False) \| deterministic (True|False) \|", line)
        assert m, line
        word, length, edges, clique, plain, det = m.groups()
        assert len(word) == int(length) and word not in rows
        rows[word] = int(edges), int(clique), plain == "True", det == "True"
    return rows


def check(total, complete, rows, compare=None):
    assert (total, complete, len(rows)) == (106271, 175, 149)
    assert sum(plain for _, _, plain, _ in rows.values()) == 74
    assert not any(det for _, _, _, det in rows.values())
    assert table(rows) == SAVED.read_text(), "Depth-16 arithmetic results changed"
    if compare:
        assert rows == original(compare), "Mismatch with original solver log"
    print("All 149 words, edge counts, clique sizes and verdicts match.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enforce all the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, help="original rung16.sh verdict file")
    args = parser.parse_args()
    check(*replay(raw_filter(16), 20, 14, depth=16), compare=args.compare)
