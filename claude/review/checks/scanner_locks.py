"""Generic frozen-prefix (lock) finder for 3-state scanners."""
import sys
sys.path.insert(0, "claude/machines")
from show import dec
from math import gcd

def quiet_set(T, n):
    qs = set()
    for q in range(n):
        t = q; ok = True
        for i in range(2*n):
            ok &= T[t,0][1] == 0; t = T[t,0][0]
        if ok: qs.add(q)
    return qs

def prim(seq):
    seq = tuple(seq); d = len(seq)
    for p in range(1, d+1):
        if d % p == 0 and seq == seq[:p]*(d//p): return seq[:p]

def block_tick(T, s, p, k):
    """scan k-bit block p from state s. returns (newp, exit) or None if the incoming bit matters."""
    q = s; outs = []
    for j in range(k):
        q, o = T[q, (p >> j) & 1]; outs.append(o)
    if T[q,0][1] != T[q,1][1]: return None
    outs.append(T[q,0][1])
    newp = sum(o << (j-1) for j, o in enumerate(outs) if j >= 1)
    return newp, q

def lock_at(T, phase, p, k):
    """phase: tuple of start states (current first). Returns new phase tuple (current first) if p is frozen and periodic, else None."""
    d = len(phase); seen = {}; t = 0; cur = p; ex = []
    while (cur, t % d) not in seen:
        seen[(cur, t % d)] = t
        r = block_tick(T, phase[t % d], cur, k)
        if r is None: return None
        cur, e = r; ex.append(e); t += 1
    if seen[(cur, t % d)] != 0: return None
    return prim(ex)   # exit states over one full cycle starting now

def find(code, n=3, K=8, maxphases=60):
    T = dec(code, n)
    phases = [(0,)]; locks = {}
    i = 0
    while i < len(phases) and len(phases) <= maxphases:
        ph = phases[i]; i += 1
        found = []
        for k in range(1, K+1):
            for p in range(1 << k):
                if any((p & ((1 << k2) - 1)) == p2 for (p2, k2, _) in found): continue
                r = lock_at(T, ph, p, k)
                if r is not None:
                    found.append((p, k, r))
                    if r not in phases: phases.append(r)
        locks[ph] = found
    return T, phases, locks

if __name__ == "__main__":
    K = int(sys.argv[1])
    for code in map(int, sys.argv[2:]):
        T, phases, locks = find(code, K=K)
        print(f"== {code}  table {' '.join(f'{q}{b}->{T[q,b][0]}/{T[q,b][1]}' for q in range(3) for b in range(2))} quiet {quiet_set(T,3)}")
        print(f"   phases: {len(phases)}", [''.join(map(str,p)) for p in phases][:12])
        for ph in phases[:12]:
            ls = locks.get(ph, [])
            print("   phase", ''.join(map(str,ph)), "locks:", len(ls), [(format(p, f'0{k}b')[::-1], ''.join(map(str,r))) for p,k,r in ls][:14])
