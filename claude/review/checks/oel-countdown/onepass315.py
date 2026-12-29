"""Check of Codex's one-pass reader for 315 (board, 29 Dec 22:15 UTC).
P = the five-state price of lean/SmallMachine315Price.lean (stepTable, payTable, fin).
Claim: Q(x) = P(x) + P(F x) is computed by one low-first pass over the canonical word
of x with at most 1 + 3*5*5 states, because a positive canonical input leaves the scanner
in state 0 or 2 and the output still to come, up to its last one, is 1 or 01.
Checks, for all x < 2^N: (a) the end-state and suffix claim, (b) one-pass price = P(x)+P(F x),
(c) Q(F x) <= Q(x), (d) number of reachable one-pass states.
"""
import json, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
R = json.load(open('orbit-evolution-lab/examples/m14/315.json'))["candidate"]["rows"]
ST = [1,2, 3,0, 4,4, 1,0, 3,2]; PAY = [2,1, 1,2, 1,1, 3,1, 1,3]
def P(x):
    a = 0; t = 0
    while x: b = x & 1; t += PAY[2*a+b]; a = ST[2*a+b]; x >>= 1
    return t + (1 if a == 2 else 0)
def F(x):
    q = 0; out = 0
    for i in range(x.bit_length() + 6):
        q, e = R[2*q + ((x >> i) & 1)]
        if i: out |= e << (i - 1)
    return out
suffix_ok = True; ends = set(); seen = set(); bad = 0; worst = -10**9
for x in range(1, 1 << N):
    q = 0; a = 0; c = 0; t = 0; n = x.bit_length()
    for i in range(n):
        b = (x >> i) & 1
        t += PAY[2*a+b]; a = ST[2*a+b]
        q, e = R[2*q+b]
        if i: t += PAY[2*c+e]; c = ST[2*c+e]
        seen.add((q, a, c) if i else ('first', q, a))
    # output still to come on the zero flush, up to its last one
    qq = q; tail = []
    for _ in range(6): qq, e = R[2*qq]; tail.append(e)
    while tail and tail[-1] == 0: tail.pop()
    ends.add((q, tuple(tail)))
    for e in tail: t += PAY[2*c+e]; c = ST[2*c+e]
    t += (1 if a == 2 else 0) + (1 if c == 2 else 0)
    fx = F(x)
    if t != P(x) + P(fx): bad += 1
    worst = max(worst, P(fx) + P(F(fx)) - P(x) - P(fx))
print(f"x < 2^{N}: scanner end states with remaining output up to its last one: {sorted(ends)}")
print(f"one-pass price differs from P(x) + P(F x) on {bad} inputs; max of Q(F x) - Q(x): {worst}")
print(f"reachable one-pass states: {len(seen)} (bound 76, including first-digit states)")
