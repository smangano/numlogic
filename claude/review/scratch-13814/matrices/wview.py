"""Print the remainder (low cell first) at each lock for a (phase, remainder) start."""
import sys
from srs import F, Q, V, W, LONG, word
def run(i, u, maxt=4000, show=80, every=1, quiet=False):
    t = 0; out = []
    while t < maxt:
        moved = True
        while moved:
            moved = False
            for row, sh, lab in ((V, 2, 'V'), (W, 3, 'W')):
                if u % 32 == row[i]:
                    out.append((t, lab, i, u.bit_length() - 5))
                    if not quiet and len(out) % every == 0: print(f"t={t:4d} {lab} phase {i} width {u.bit_length():4d}  {word(u)[:show]}")
                    i, u = (i + sh) % 6, u // 32; moved = True
        if u in (0, 1, LONG[i]):
            if not quiet: print(f"t={t:4d} ending phase {i} u={u}")
            break
        i, u = (i + 1) % 6, F(u ^ Q[i]); t += 1
    return out
if __name__ == "__main__":
    i = int(sys.argv[1]); u = eval(sys.argv[2]); show = int(sys.argv[3]) if len(sys.argv) > 3 else 80
    run(i, u, show=show)
