#!/usr/bin/env python3
"""Weights, not counts: the exact law of column words of table 1494 for a uniformly random input.

Bit m of the input is independent of the word at column m (which depends on bits 0..m-1), so the column word is a
Markov chain in the column index: u_(m+1) = D_bit(u_m) + start state, with a fair bit.  The weight of a class is its
path probability.  A window of r ticks at depth k (the first r letters of u_(r-1+k)) follows by k more cells.

  python3 -B claude/review/checks/merged-search/arrivals.py classes 26    entropy of the class against log2 of the count
  python3 -B claude/review/checks/merged-search/arrivals.py deep          law of a window at a deep column, by depth
  python3 -B claude/review/checks/merged-search/arrivals.py memory        how predictable the next arrivals are given the past
"""
import math, sys
from strip import D, START

def law_U(m, counts=False):
    S = {(START,): 1 if counts else 1.0}
    for _ in range(m):
        T = {}
        for w, p in S.items():
            for b in (0, 1):
                v = D(w, b) + (START,); T[v] = T.get(v, 0) + (p if counts else p / 2)
        S = T
    return S

def deeper(S, k):
    for _ in range(k):
        T = {}
        for w, p in S.items():
            for b in (0, 1):
                v = D(w, b); T[v] = T.get(v, 0.0) + p / 2
        S = T
    return S

name = lambda w: "".join("ABC"[q] for q in w)

def mode_classes(N):
    S = {(START,): 1}
    for n in range(1, N + 1):
        T = {}
        for w, c in S.items():
            for b in (0, 1):
                v = D(w, b) + (START,); T[v] = T.get(v, 0) + c
        S = T
        if n % 4 == 0 or n == N:
            tot = 2 ** n; H = -sum(c / tot * math.log2(c / tot) for c in S.values()); big = max(S.items(), key=lambda kv: kv[1])
            print(f"n={n}: classes of all n-bit strings {len(S)} (log2 {math.log2(len(S)):.2f}); entropy of the class {H:.2f} bits; "
                  f"heaviest class {big[1]} inputs = {big[1] * len(S) / tot:.1f} times the mean"
                  + (f", word {name(big[0])}" if n <= 16 else f", all A: {set(big[0]) == {0}}"), flush=True)

def mode_deep():
    for r in (9, 12, 15, 18):
        S = law_U(r - 1); done = 0
        for k in (0, 10, 20, 40):
            S = deeper(S, k - done); done = k
            H = -sum(p * math.log2(p) for p in S.values()); top = max(S.items(), key=lambda kv: kv[1])
            print(f"r={r} depth +{k}: support {len(S)}, entropy {H:.3f} bits, likeliest window {name(top[0])} with chance 2^-{-math.log2(top[1]):.2f}")

def mode_memory():
    r = 18; S = deeper(law_U(r - 1), 30)
    for a in (6, 9, 12):
        past, fut, best = {}, {}, {}
        for w, p in S.items():
            v, z = w[:a], w[a:]
            past[v] = past.get(v, 0.0) + p; fut[z] = fut.get(z, 0.0) + p
            if p > best.get(v, (0.0, None))[0]: best[v] = (p, z)
        ratio = max(((p / past[w[:a]]) / fut[w[a:]], w) for w, p in S.items())
        worst = max((best[v][0] / past[v], v) for v in past)
        print(f"past {a} ticks, future {r - a}: likeliest future over all pasts: chance {worst[0]:.3f} after {name(worst[1])} -> "
              f"{name(best[worst[1]][1])}; plain chance of the likeliest future {max(fut.values()):.4f}; largest "
              f"(chance given the past)/(plain chance) = {ratio[0]:.0f} at {name(ratio[1][:a])}|{name(ratio[1][a:])}")

if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0] == "classes": mode_classes(int(a[1]) if len(a) > 1 else 24)
    elif a[0] == "deep": mode_deep()
    elif a[0] == "memory": mode_memory()
