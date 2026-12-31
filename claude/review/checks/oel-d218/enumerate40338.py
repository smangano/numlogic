"""How hard are the ideas in the 40338 program to find by brute force, once their shape is given? No Lean.
Run anywhere: python3 enumerate40338.py"""
import itertools, time
def table(c): return [divmod(c // 6**i % 6, 2) for i in range(6)]
def tick(T):
    def F(x):
        q = 0; out = 0; n = x
        for i in range(x.bit_length() + 2):
            q, o = T[2*q + (n & 1)]; out |= o << i; n >>= 1
        return out >> 1
    return F
def insertions(c, m, jmax, ys=64):
    """Maps T(2^m y + r) = 2^(m+j) y + c_r, on a set R of residues closed under the tick, with F T = T F."""
    F = tick(table(c)); M = 1 << m; val = {x: F(x) for x in range(M*ys)}
    succ = {r: {val[M*y+r] % M for y in range(ys)} for r in range(M)}
    found = set()
    for j in range(1, jmax+1):
        for r0 in range(M):
            for c0 in range(M << j):
                asg = {r0: c0}; todo = [r0]; ok = True
                while todo and ok:
                    r = todo.pop()
                    for y in range(ys):
                        fx = val[M*y+r]; s = fx % M
                        need = F(((M*y) << j) + asg[r]) - ((fx - s) << j)
                        if s in asg:
                            if asg[s] != need: ok = False; break
                        elif 0 <= need < (M << j): asg[s] = need; todo.append(s)
                        else: ok = False; break
                if ok: found.add((j, tuple(sorted(asg.items()))))
    return sorted(found)
if __name__ == "__main__":
    t = time.time(); F = tick(table(40338))
    I = insertions(40338, 2, 3)
    print(f"40338, inserted blocks of 1 to 3 digits that commute with the tick: {len(I)}, {time.time()-t:.1f}s")
    for x in I: print("  ", x)
    V = lambda x: 8*x + 5*(x % 4) - 4
    W = lambda x: 8*x + 7 - x % 4
    good = [x for x in range(1 << 11) if x % 4 in (1, 2)]
    print("  published V, W as constants:", {r: V(r) for r in (1, 2)}, {r: W(r) for r in (1, 2)})
    t = time.time(); hits = []; n = 0
    for nx in itertools.product((0, 1), repeat=4):
        for pay in itertools.product((0, 1), repeat=4):
            for end in itertools.product((0, 1), repeat=2):
                n += 1
                def D(x):
                    k = x % 2; u = x >> 2; s = 0
                    while u: s += pay[2*k+(u&1)]; k = nx[2*k+(u&1)]; u >>= 1
                    return s + end[k]
                if all(D(F(x)) <= D(x) and D(W(x)) == D(x) and D(V(x)) > D(x) for x in good): hits.append((n, nx, pay, end))
    print(f"two-state digit counters: {n} tried, {len(hits)} fall along the tick, ignore W and charge V, {time.time()-t:.1f}s")
    for h in hits: print("  ", h)
