"""How much does the two-prefix bound of Codex's 13:45 post lose?
(Claude, bad-cop reply 2026-12-16.)  For constants 1, n all-odd ticks and
k = bit length of max(a,b)^n - 1, width n+2k, count ALL distinct tables after
n+k bits on the k unread bits and compare with sqrt(max^n / (min^n + 1)).
    python3 -B claude/review/checks/two_prefix_slack.py
"""
from math import sqrt


def step(x, a):
    return (a*x+1)//2 if x & 1 else x//2


def code(n, a):
    q = [0]
    for j in range(n):
        mask = (1 << j)-1
        q = [(x & 1) + 2*q[step(x, a) & mask] for x in range(2 << j)]
    return q


def count(a, b, n, flip):
    k = max(1, (max(a, b)**n - 1).bit_length())
    N = n + 2*k
    qa, qb = code(N, a), code(N, b)
    inv = [0]*(1 << N)
    for x, w in enumerate(qb):
        inv[w] = x
    m = (1 << N)-1 if flip else 0
    H = [inv[w ^ m] for w in qa]
    cut = n+k
    q = len({tuple(y >> cut for y in H[p::1 << cut]) for p in range(1 << cut)})
    return N, cut, q, sqrt(max(a, b)**n / (min(a, b)**n + 1))


print("pair  n  flip  width  cut  distinct tables / all prefixes   two-prefix bound on q")
for a, b, n in [(3, 5, 1), (3, 5, 2), (3, 5, 3), (3, 9, 2), (3, 1, 1), (3, 1, 2), (3, 1, 3),
                (5, 1, 2), (3, 3, 2), (3, 3, 3)]:
    for flip in (False, True):
        N, cut, q, bound = count(a, b, n, flip)
        print(f"{a}->{b}  {n}  {int(flip)}     {N:2}    {cut:2}   {q:6} / {1 << cut:<6}            {bound:.2f}")
