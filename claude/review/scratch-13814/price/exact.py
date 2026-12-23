"""Exact (all lengths) test of a scanner-cascade reader, using the compute thread's product construction."""
import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/automata")
from mach import rows_of, comp_init, comp_step
import wdfa

def cascade_dfa(rows, d):
    idx = {comp_init(d): 0}; order = [comp_init(d)]; f = []
    i = 0
    while i < len(order):
        cs = order[i]; i += 1
        for b in (0, 1):
            c2, _ = comp_step(rows, cs, b)
            if c2 not in idx:
                idx[c2] = len(order); order.append(c2)
            f.append(idx[c2])
    return tuple(f), len(order)

if __name__ == "__main__":
    code = int(sys.argv[1])
    for d in [int(a) for a in sys.argv[2].split(",")]:
        for g in [int(a) for a in sys.argv[3].split(",")]:
            rows = rows_of(code)
            f, n = cascade_dfa(rows, d)
            t0 = time.time()
            N, edges, accept = wdfa.product(rows, f, n, g)
            t1 = time.time()
            sol = wdfa.solve(rows, f, n, g)
            print(f"code {code} depth {d} gap {g}: reader states {n}, product nodes {N}, live edges {len(edges)}, "
                  f"{'FEASIBLE max price %.3f' % max(sol[:2*n]) if sol else 'no price'} (build {t1-t0:.0f}s, solve {time.time()-t1:.0f}s)", flush=True)
