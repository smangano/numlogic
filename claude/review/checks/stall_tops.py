"""Windows of 1611 (or 20358) that lie on a two-sided stall path, grown
one bit at a time, and the real cycles among them (board 2026-12-22
21:35 UTC, PR 43).  A window of k bits is the whole word when the word
has k bits, so real cycles of width k are among the candidates."""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step


def run(code, K):
    T = dec(code, 3)

    def move(w, q, k):
        out = 0
        for i in range(k):
            q, o = T[q, (w >> i) & 1]; out |= o << i
        j = k
        for _ in range(6):
            q, o = T[q, 0]; out |= o << j; j += 1
        top = out.bit_length()
        return (out >> (top - k)) & ((1 << k) - 1), top - 1 - k

    def two_sided(cand, k):
        st = {w: {v for v, d in (move(w, q, k) for q in range(3)) if d == 0 and v in cand} for w in cand}
        A = set(cand)
        while True:
            pred = {v for w in A for v in st[w] if v in A}
            B = {w for w in A if w in pred and st[w] & A}
            if B == A: return A
            A = B

    A = two_sided(set(range(8, 16)), 4)
    print("k  two-sided stall windows  real cycles of that width (least element, period)")
    for k in range(5, K + 1):
        cand = {(w << 1) | b for w in A for b in (0, 1)}
        A = two_sided(cand, k)
        cyc = set()
        for w in A:
            y, seen = w, {}
            for t in range(4 * k + 80):
                if y.bit_length() != k: break
                if y in seen:
                    if y == w: cyc.add((min(seen), t))
                    break
                seen[y] = t; y = step(T, 3, y)
        print(k, len(A), sorted(cyc))


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]))
