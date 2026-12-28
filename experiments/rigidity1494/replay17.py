"""Generate the depth-16 candidate words from the integer rule of 1494.

Independent replay of the enumeration in Claude's 17-state argument.
Requires Python 3.10+ and a C++17 compiler. No solver or saved automaton.
Example: python3 replay17.py --output /tmp/words.tsv

The output is sorted, without a header, with tab-separated word, number
of ordinary edges and exact clique size. The optional --control runs the
previous 15-state budget instead and checks all three fields against the
saved depth-16 control after the search.
"""

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

from free_bit import scan

SOURCE = Path(__file__).resolve().with_suffix(".cpp")
CONTROL = SOURCE.parents[2] / "results/rigidity1494/depth16.tsv"


def replay(control):
    # As in symbolic_cuts.raw_filter(16), project both possible successors
    # of every low ending at each of the two possible parent parities.
    transitions = "".join(f"{scan(0, x)//2} {scan(1, x)//2}\n" for x in range(1 << 17))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "replay17"
        subprocess.run(["c++", "-O3", "-std=c++17", str(SOURCE), "-o", str(exe)], check=True)
        proc = subprocess.run([str(exe), "20" if control else "22"], text=True,
                              input=transitions, stdout=subprocess.PIPE, check=True)
    words = [line.split("\t") for line in proc.stdout.splitlines()]
    assert [w for w, _, _ in words] == sorted({w for w, _, _ in words})
    if control:
        prior = [line.split("\t")[:3] for line in CONTROL.read_text().splitlines()[1:]]
        assert words == prior, "Control words, edge counts or clique sizes changed"
    sizes = Counter(int(size) for _, _, size in words)
    print(f"{len(words)} unique words, clique histogram {dict(sorted(sizes.items()))}")
    return proc.stdout


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enforce all the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the three-column TSV")
    parser.add_argument("--control", action="store_true", help="check the earlier gap-20 run")
    args = parser.parse_args()
    result = replay(args.control)
    if args.output:
        args.output.write_text(result)
