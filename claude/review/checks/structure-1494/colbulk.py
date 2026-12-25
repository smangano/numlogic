"""Exact law of the states entering a column far above the bottom of a random row of 1494
(notes/1494-columns.md, Section 3).

    python3 -B colbulk.py T            table for 1..T ticks (T = 24: 5 s, 0.3 GB)
    python3 -B colbulk.py T hankel     also the rank of the table "chance of past word followed by future word"

For a random row the bit of a cell is independent of the word the cell receives, so the words of successive
columns form a Markov chain: word -> cell(word, fair bit).  Deep in the row its law does not depend on the column;
that law nu is the stationary law of the chain.  The first t letters of the image depend only on the first t
letters, so the chains for t = 1, 2, ... form a tower and nu on t-letter words is computed level by level, keeping
only the recurrent words.  Floating point; words of chance below 2^(-2t-30) after 4t+80 steps are dropped (the
smallest recurrent chance is about 2^(-2t)).
"""
import sys
import numpy as np

A, B, C = 0, 1, 2
SEND0 = np.array([A, C, A])
SEND1 = np.array([B, A, A])


def tower(T):
    img = [np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.int64)]     # index of the image of each word
    par = np.zeros(1, dtype=np.int8)                                     # parity of its letters other than A
    code = np.zeros(1, dtype=np.int64)                                   # the word in base 3, first letter first
    p = np.ones(1)
    rows = []
    for t in range(1, T + 1):
        n = len(p)
        i = np.repeat(np.arange(n), 3)
        s = np.tile(np.arange(3), n)
        nimg = []
        for b in (0, 1):
            st = par[i] ^ b
            nimg.append(img[b][i] * 3 + np.where(st == 0, SEND0[s], SEND1[s]))
        q = np.repeat(p, 3) / 3.0
        for _ in range(4 * t + 80):
            q = 0.5 * (np.bincount(nimg[0], weights=q, minlength=3 * n) + np.bincount(nimg[1], weights=q, minlength=3 * n))
        keep = q > 2.0 ** (-2 * t - 30)
        new = np.cumsum(keep) - 1
        assert keep[nimg[0][keep]].all() and keep[nimg[1][keep]].all()
        img = [new[nimg[0][keep]], new[nimg[1][keep]]]
        par = (par[i] ^ (s != 0)).astype(np.int8)[keep]
        code = (code[i] * 3 + s)[keep]
        p = q[keep] / q[keep].sum()
        rows.append((t, len(p), float(-(p * np.log2(p)).sum()), float(-np.log2(p.max()))))
    return code, p, rows


def obeys_gap_rule(code, T):
    """Vectorised gap rule on all words: letter = ticks since the previous letter other than A, mod 3."""
    ok = np.ones(len(code), dtype=bool)
    since = np.full(len(code), -1)                                       # -1: no letter other than A yet
    for j in range(T):
        s = (code // 3 ** (T - 1 - j)) % 3
        since = np.where(since >= 0, since + 1, since)
        ev = s != 0
        ok &= ~(ev & (since >= 0) & (since % 3 != s))
        since = np.where(ev, 0, since)
    return ok


def main():
    T = int(sys.argv[1])
    code, p, rows = tower(T)
    print("ticks   words   entropy  increase  -log2(largest chance)")
    prev = 0.0
    for t, n, h, m in rows:
        print(f"{t:5d} {n:8d} {h:9.4f} {h - prev:8.4f} {m:9.3f}")
        prev = h
    d = [rows[i][2] - rows[i - 1][2] for i in range(1, len(rows))]
    if T >= 24:
        c = (d[10] - d[22]) / (1 / 12 - 1 / 24)                          # increase(t) = h + c/t through t = 12 and 24
        print("entropy increase fitted as h + c/t through t = 12 and 24: h = %.4f bits per tick" % (d[22] - c / 24))
    bad = int((~obeys_gap_rule(code, T)).sum())
    print(f"gap rule on the {len(code)} words of {T} ticks: {bad} violations")
    if len(sys.argv) > 2 and sys.argv[2] == "hankel":
        order = np.argsort(code)
        code, p = code[order], p[order]
        for k, l in ((3, 3), (4, 4), (5, 5), (6, 6), (6, 7)):
            if k + l > T:
                continue
            pre = code // 3 ** (T - k - l)                               # the first k+l letters
            past, fut = pre // 3 ** l, pre % 3 ** l
            pi = {v: j for j, v in enumerate(np.unique(past))}
            fi = {v: j for j, v in enumerate(np.unique(fut))}
            M = np.zeros((len(pi), len(fi)))
            np.add.at(M, ([pi[v] for v in past], [fi[v] for v in fut]), p)
            sv = np.linalg.svd(M, compute_uv=False)
            print(f"past {k} future {l}: {M.shape[0]} x {M.shape[1]} table, singular values above 1e-9: {int((sv > 1e-9).sum())}")


if __name__ == "__main__":
    main()
