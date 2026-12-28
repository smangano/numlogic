"""Codex's 588-step path ends with 23 copies of the width pattern Q = SGGSGGSGGGSGGGSGGG. Every control sequence from its endpoint, kept while the moves follow Q."""
import os, re
T = [1494 // 6 ** j % 6 for j in range(6)]
def g(c, y):
    o = i = 0; q = c
    while y or q: e = T[2 * q + (y & 1)]; o |= (e & 1) << i; i += 1; q = e >> 1; y >>= 1
    return o >> 1
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', '..', 'lean', 'SmallMachine1494FreeWitness.lean')).read()
u = int(re.search(r"def choices : Nat :=\s*(0x[\da-f]+)", src)[1], 16); y = 1
for _ in range(588): u, b = divmod(u, 2); y = g(b, y)
Q = "SGGSGGSGGGSGGGSGGG"; cur = {y}; t = 0; same = 0
while cur:
    want = 1 if Q[t % 18] == 'G' else -2; nxt = set()
    for z in cur:
        m = [g(c, z).bit_length() - z.bit_length() for c in (0, 1)]; same += m[0] == m[1]
        for c in (0, 1):
            if m[c] == want: nxt.add(g(c, z))
    print(f"tick {t + 1}: wanted {Q[t % 18]}, rows that comply {len(nxt)}", flush=True) if not nxt or t % 6 == 5 else None
    cur = nxt; t += 1
print(f"all control sequences leave Q at tick {t} after the endpoint; rows where both controls gave the same move: {same}")
