"""cover_check.py - check the loop cover of SmallMachineLoopCover (claude-machines/switch_cover.txt) with loops.py.

For every width k from 27 to KMAX: some listed word has k in one of its classes, and that word gives a legal closed
walk of positive weight and at most nine pairs at width k by direct replay.  Also checks the classes cover every
residue modulo 360.  Widths 5 to 26 are checked by search over all words of at most nine pairs.

  python3 -B cover_check.py [KMAX]     default 1200
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "switch_loops"))
from loops import loop, words

rows = []
for line in (Path(__file__).resolve().parent.parent / "switch_cover.txt").read_text().split("\n"):
    f = line.split()
    if f: rows.append((tuple(map(int, f[0])), int(f[3]), set(map(int, f[4:]))))
assert all(360 % p == 0 for _, p, _ in rows)
assert all(any(c % p in cl for _, p, cl in rows) for c in range(360)), "classes do not cover"
kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
for k in range(27, kmax + 1):
    hit = [w for w, p, cl in rows if k % p in cl]
    assert hit and len(hit[0]) <= 18 and loop(hit[0], k) is not None, k
small = {}
for w in words(9):
    for k in range(5, 27):
        if k not in small and loop(w, k): small[k] = "".join(map(str, w))
    if len(small) == 22: break
assert len(small) == 22
print("cover: %d words, all classes modulo 360 covered, replayed at every width 27 to %d; widths 5 to 26 by search: %s" % (len(rows), kmax, small))
