"""Independent checks for PR 131 (shared 1/6 bound for 1494, 14031, 18015). Uses no code of Codex's.

1. Decode the three codes (base-six digits, as in claude/review/checks/transient_review.py) and print the tables.
2. Check on every x < 2^16 that the tick of 14031 (18015) equals the scan of 1494 started in state 1 (2), with the
   states renamed by adding 1 (2) mod 3, low output bit dropped, flush included.
3. Small rows: ticks of 0 and 1 on each machine.
4. Numeric test of 6 (w_t - max(w_0, 143)) <= t + 41 on random inputs of 144 to 300 bits for 400 ticks, per machine.
Run: python3 claude/review/checks/pr131-shared/starts.py"""
import random
def table(code): return [divmod(code // 6 ** j % 6, 2) for j in range(6)]      # entry 2*state + bit -> (next state, output)
def tick(T, x, start=0):
    s, out, j = start, 0, 0
    while x >> j or T[2 * s] != (s, 0) or (j == 0 and False):
        b = (x >> j) & 1; s, e = T[2 * s + b]; out |= e << j; j += 1
        if j > x.bit_length() + 8: raise SystemExit("flush did not end")
    return out >> 1
T = {c: table(c) for c in (1494, 14031, 18015)}
for c in T: print(c, "table (state, bit) -> (next, out):", T[c])
for c, k in ((14031, 1), (18015, 2)):
    ren = [(2 * ((s - k) % 3) + b) for s in range(3) for b in range(2)]
    same_table = all(T[c][2 * s + b] == ((T[1494][2 * ((s + k) % 3) + b][0] - k) % 3, T[1494][2 * ((s + k) % 3) + b][1]) for s in range(3) for b in range(2))
    def scan_from(x, q):                       # 1494 rule started in state q, flushed with zeros until it rests in state 0 (A)
        s, out, j = q, 0, 0
        while x >> j or s != 0:
            b = (x >> j) & 1; s, e = T[1494][2 * s + b]; out |= e << j; j += 1
            if j > x.bit_length() + 8: return None
        return out >> 1
    bad = [x for x in range(1 << 16) if tick(T[c], x) != scan_from(x, k)]
    print(f"{c}: table is 1494's with every state shifted by {k}: {same_table}; ticks equal 1494 started in state {k} on all x < 2^16: {not bad}", bad[:5])
for c in T: print(c, "tick(0), tick(1):", tick(T[c], 0), tick(T[c], 1))
random.seed(131)
for c in T:
    worst = -10 ** 9
    for trial in range(200):
        n = random.randint(144, 300); x = random.getrandbits(n) | 1 << (n - 1); y = x
        for t in range(1, 401):
            y = tick(T[c], y); worst = max(worst, 6 * (y.bit_length() - max(n, 143)) - t)
    print(c, "largest 6(w_t - max(w_0,143)) - t over 200 random inputs, 400 ticks:", worst, "(theorem: at most 41)")
