"""D2.10 (PR 150), own tick for 14031: which gaps d have a zero-prefix witness?

rho_h(k) = entrance (1 or 2) through which 2^k * h first reaches zero, or '.' if
the orbit ends in another cycle.  A gap d is witnessed at position 0 by h when
rho_h(0) and rho_h(d) are both defined and differ.  By Codex's lift a gap
witnessed at position 0 is witnessed at every position.  Single orbits only;
no census of a wider range.
"""
import sys
rows = [[1, 1], [2, 0], [2, 1], [2, 0], [2, 0], [0, 1]]
def F(x):
    q = 0; out = []; n = x
    for _ in range(x.bit_length() + 2):
        q, o = rows[2*q + (n & 1)]; out.append(o); n >>= 1
    return sum(o << i for i, o in enumerate(out[1:]))
memo = {}
def route(x, cap=200000):
    path = []; seen = set(); y = x; res = "?"
    for _ in range(cap):
        if y in memo: res = memo[y]; break
        if y == 0: res = None; break
        if y in seen: res = "."; break
        seen.add(y); path.append(y); y = F(y)
    last = None
    for z in reversed(path):
        if res is None: res = str(z)        # z is the last positive value: 1 or 2
        memo[z] = res
    return memo.get(x, res)
print("lift example:", end=" ")
a, b = 5440, 348160
for _ in range(6): a, b = F(a), F(b)
print("six ticks from 5440 and 348160 give", a, b, "| routes of 9 and 576:", route(9), route(576))
K = int(sys.argv[1]) if len(sys.argv) > 1 else 64; H = int(sys.argv[2]) if len(sys.argv) > 2 else 64
wit = {}
for h in range(1, H, 2):
    s = [route(h << k) for k in range(K + 1)]
    if h < 24: print(f"h = {h:2d}: " + "".join(s))
    if s[0] in "12":
        for d in range(1, K + 1):
            if s[d] in "12" and s[d] != s[0]: wit.setdefault(d, h)
miss = [d for d in range(1, K + 1) if d not in wit]
print(f"gaps 1..{K} witnessed at position 0 by some odd h < {H}: {len(wit)} of {K}; missing: {miss}")
print("unresolved orbits (cap reached):", sum(1 for v in memo.values() if v == '?'), "| largest width seen:", max(z.bit_length() for z in memo))
