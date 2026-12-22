"""Top-window game for the two machines whose width never falls
(board 2026-12-22 20:44 UTC).

Node: the top k bits of the word (top bit 1).  Move: any scanner state q
arriving at the bottom of the window.  The top k bits of the next word
and the width change depend only on (window, q).  If the moves with
width change 0 contain no cycle, then every word of width at least k
grows infinitely often, whatever its lower bits do.  A stall cycle
proves nothing: the lower bits may be unable to supply those states."""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step


def game(code, k):
    T = dec(code, 3)
    def move(w, q):
        # w: k bits, bit 0 = lowest of the window; window sits at positions 0..k-1
        out, i = 0, 0
        for i in range(k):
            q, o = T[q, (w >> i) & 1]; out |= o << i
        j = k
        for _ in range(8):
            q, o = T[q, 0]; out |= o << j; j += 1
        d = out.bit_length() - 1 - k          # raw width minus dropped bit minus k
        top = out.bit_length()
        return (out >> (top - k)) & ((1 << k) - 1), d
    nodes = range(1 << (k - 1), 1 << k)
    edges = {w: [move(w, q) for q in range(3)] for w in nodes}
    return edges


def stall_cycle(edges):
    stall = {w: sorted({v for v, d in e if d == 0}) for w, e in edges.items()}
    alive = set(stall)
    changed = True
    while changed:                       # prune nodes with no stalling move into the alive set
        changed = False
        for w in list(alive):
            if not any(v in alive for v in stall[w]):
                alive.discard(w); changed = True
    return alive, stall


def main():
    for code in (1611, 20358):
        T = dec(code, 3)
        # sanity: the window rule agrees with the real tick for every word and its true arriving state
        for k in (3, 5):
            edges = game(code, k); bad = 0
            for x in range(1 << k, 1 << 13):
                n = x.bit_length(); q = 0
                for i in range(n - k): q = T[q, (x >> i) & 1][0]
                y = step(T, 3, x)
                w2, d = [e for e in [edges[x >> (n - k)][q]]][0]
                if y.bit_length() - n != d or (y >> (y.bit_length() - k)) != w2: bad += 1
            print(code, "window rule mismatches against the real tick, k =", k, ":", bad)
        for k in range(1, 15):
            edges = game(code, k)
            alive, stall = stall_cycle(edges)
            ds = sorted({d for e in edges.values() for _, d in e})
            print(code, "k", k, "width changes", ds, "windows that can stall forever:", len(alive), "of", len(edges),
                  [bin(w)[2:][::-1] for w in sorted(alive)[:4]])


if __name__ == "__main__":
    main()
