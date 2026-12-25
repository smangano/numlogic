"""Does a past on Q force the top of a row?  (notes/1494-columns.md, Section 11.7.)

A top is the first D bits of a row from the top down.  By the lemma "the top decides the past" (top_history.py) it
decides some number of the moves into the row, most recent first.  The script extends tops bit by bit and keeps
those whose decided moves agree with Q read backward, ending just before the chosen phase of the period.  It prints,
for every depth D, the number of tops kept and the largest number of moves one of them decides, then for the last
depth the tops that decide the most moves and what they have in common.

    python3 -B qtops.py PHASE DEPTH        (phase 0, depth 32: about 40 s)
"""
import os, sys
from top_history import back_moves
PER = "SGGSGGSGGGSGGGSGGG"

def main():
    ph, maxdepth = int(sys.argv[1]), int(sys.argv[2])
    level, out = [[1]], []
    for d in range(2, maxdepth + 1):
        nxt = []
        for t in level:
            for b in (0, 1):
                u = t + [b]
                if all(m == PER[(ph - 1 - i) % 18] for i, m in enumerate(back_moves(u))):
                    nxt.append(u)
        level = nxt
        out.append("%d:%d(%d)" % (d, len(level), max(len(back_moves(u)) for u in level)))
    print("phase", ph, "| depth:tops kept(most moves decided by one of them)")
    print(" ".join(out))
    dec = [(len(back_moves(u)), "".join(map(str, u))) for u in level]
    top = max(d for d, s in dec)
    best = [s for d, s in dec if d == top]
    print(f"tops of {maxdepth} bits that decide {top} moves: {len(best)}; their common beginning: "
          f"{os.path.commonprefix(best)!r} ({len(os.path.commonprefix(best))} bits)")
    for k in range(top - 1, max(top - 5, 0), -1):
        sel = [s for d, s in dec if d >= k]
        print(f"  at least {k} moves: {len(sel)} tops, common beginning {len(os.path.commonprefix(sel))} bits")

if __name__ == "__main__":
    main()
