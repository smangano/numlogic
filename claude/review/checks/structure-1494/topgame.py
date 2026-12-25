"""Can the top of a row of a scanning machine be stopped from climbing by what arrives from below?

    python3 -B topgame.py CODE K [HORIZON]        e.g.  python3 -B topgame.py 1611 16 1024
    python3 -B topgame.py test                    soundness test against real orbits, all six tables

Moving-cut adversary: keep the top K bits of the row; at every tick the scan arrives below them in any of the
three states; afterwards keep the top K bits again (bits that come into view from below are the adversary's choice).
D_j(x) = least total change of width over j ticks from kept top x.  If D_j(x) grows without bound for some x, no
lower part can stop rows with that top from climbing.
"""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
from show import dec


def build(code, K):
    T = dec(code, 3)
    quiet = set()
    for q in range(3):
        t, ok = q, True
        for _ in range(6):
            ok &= T[t, 0][1] == 0
            t = T[t, 0][0]
        if ok:
            quiet.add(q)
    N = 1 << (K - 1)
    succ = np.zeros((3, N), dtype=np.int64)     # successor base (top K bits, unknown low bits zero)
    unk = np.zeros((3, N), dtype=np.int64)      # number of unknown low bits
    dw = np.zeros((3, N), dtype=np.int64)       # change of width after the drop
    for idx in range(N):
        x = idx | N                             # K bits, top bit set; bit i = position i above the cut
        for q0 in range(3):
            q, y = q0, 0
            for i in range(K):
                q, o = T[q, (x >> i) & 1]
                y |= o << i
            i = K
            while q not in quiet:
                q, o = T[q, 0]
                y |= o << i
                i += 1
            if y == 0:
                succ[q0, idx], unk[q0, idx], dw[q0, idx] = 0, K - 1, -K - 1      # the top fell below the cut
                continue
            p = y.bit_length() - 1              # new top position; old top at K - 1
            d = p - (K - 1)
            if d >= 0:
                nw = y >> d                     # top K bits
                succ[q0, idx], unk[q0, idx] = nw & (N - 1), 0
            else:
                nw = y << (-d)
                succ[q0, idx], unk[q0, idx] = nw & (N - 1), -d
            dw[q0, idx] = d - 1
    return succ, unk, dw


def iterate(code, K, horizon):
    succ, unk, dw = build(code, K)
    N = 1 << (K - 1)
    D = np.zeros(N, dtype=np.int64)
    report = sorted({1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, horizon})
    maxu = int(unk.max())
    for j in range(1, horizon + 1):
        # block minima over unknown low bits
        mins = [D]
        for u in range(1, maxu + 1):
            m = D.reshape(-1, 1 << u).min(axis=1) if (1 << u) <= N else np.full(1, D.min())
            mins.append(m)
        best = None
        for q in range(3):
            val = np.empty(N, dtype=np.int64)
            for u in range(maxu + 1):
                sel = unk[q] == u
                if sel.any():
                    val[sel] = mins[u][succ[q][sel] >> u] if (1 << u) <= N else mins[u][0]
            val = val + dw[q]
            best = val if best is None else np.minimum(best, val)
        D = best
        if j in report:
            print(f"  code {code} K {K} after {j} ticks: least change of width over tops: min {D.min()}, max {D.max()}, "
                  f"tops with change >= 1: {(D >= 1).sum()} of {N}", flush=True)
    return D


def soundness():
    import contextlib, io, random
    from show import step
    random.seed(5)
    K, J = 10, 12
    for code in (1611, 11286, 20358, 23643, 28724, 1494):
        with contextlib.redirect_stdout(io.StringIO()):
            D = iterate(code, K, J)
        T = dec(code, 3)
        worst = None
        for _ in range(4000):
            w = random.randint(60, 90)
            x = random.getrandbits(w - 1) | (1 << (w - 1))
            y = x
            for _ in range(J):
                y = step(T, 3, y)
            real = y.bit_length() - w
            bound = int(D[(x >> (w - K)) & ((1 << (K - 1)) - 1)])
            assert real >= bound, (code, hex(x), real, bound)
            worst = real - bound if worst is None else min(worst, real - bound)
        print(f"code {code}: 4000 random rows of 60 to 90 bits, {J} ticks: real change >= game value in every case "
              f"(smallest margin {worst})")


if __name__ == "__main__":
    if sys.argv[1] == "test":
        soundness()
        sys.exit(0)
    code, K = int(sys.argv[1]), int(sys.argv[2])
    horizon = int(sys.argv[3]) if len(sys.argv) > 3 else 512
    iterate(code, K, horizon)
