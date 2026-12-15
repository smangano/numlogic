#!/usr/bin/env python3
"""Hand the width-B Collatz circuit to a SAT solver.

Claim at width B (the induction step on width): every input whose top lit
wire is B-1 reaches, within N ticks, a state with no lit wire at B-1 or above.
N and the number of wires W are taken from an exhaustive run, so the claim is
true and the circuit is exact up to the tick where each input drops.

The CNF asserts the negation: an input with top wire B-1 whose state keeps a
lit wire at or above B-1 for N ticks. The solver must prove there is none.
We record the number of conflicts (learned clauses) it needs.

Usage: satwidth.py CADICAL B_from B_to [seconds_per_instance]
"""
import subprocess, sys, time, re, os, tempfile

def exhaustive(B):
    """Worst drop tick and worst width before the drop, over inputs with top wire B-1."""
    floor = 1 << (B - 1)
    worst_t, worst_w = 0, B
    for x in range(floor, 1 << B):
        v, t = x, 0
        while v >= floor:
            v = (3 * v + 1) // 2 if v & 1 else v // 2
            t += 1
            if v.bit_length() > worst_w:
                worst_w = v.bit_length()
        if t > worst_t:
            worst_t = t
    return worst_t, worst_w

class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
    def var(self):
        self.n += 1
        return self.n
    def add(self, *lits):
        self.clauses.append(lits)
    def xor3(self, u, a, b, c):
        for sa in (1, -1):
            for sb in (1, -1):
                for sc in (1, -1):
                    parity = (sa < 0) ^ (sb < 0) ^ (sc < 0)   # value of a^b^c when all literals false
                    # clause forbids: a=(sa<0), b=(sb<0), c=(sc<0), u != a^b^c
                    self.add(sa * a, sb * b, sc * c, -u if not parity else u)
    def maj(self, m, a, b, c):
        self.add(-a, -b, m); self.add(-a, -c, m); self.add(-b, -c, m)
        self.add(a, b, -m); self.add(a, c, -m); self.add(b, c, -m)
    def mux(self, n, p, z, y):
        self.add(-p, -z, n); self.add(-p, z, -n)
        self.add(p, -y, n); self.add(p, y, -n)
    def write(self, path):
        with open(path, 'w') as f:
            f.write(f"p cnf {self.n} {len(self.clauses)}\n")
            for c in self.clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')

def build(B, N, W):
    cnf = CNF()
    T = cnf.var(); cnf.add(T)          # constant true
    F = -T
    x = [[cnf.var() for _ in range(W)] for _ in range(N + 1)]
    for i in range(B, W):
        cnf.add(-x[0][i])
    cnf.add(x[0][B - 1])
    for t in range(N + 1):
        cnf.add(*[x[t][i] for i in range(B - 1, W)])
    for t in range(N):
        cur = x[t]
        p = cur[0]
        # u = cur + 2*cur + 1, column k: a=cur[k], b=cur[k-1], carry c_k (c_0 = 1)
        carry = cur[0]                 # c_1 = maj(cur[0], 0, 1) = cur[0]
        for i in range(W):
            k = i + 1                  # z_i is sum bit k
            a = cur[k] if k < W else F
            b = cur[k - 1]
            u = cnf.var()
            cnf.xor3(u, a, b, carry)
            y = cur[i + 1] if i + 1 < W else F
            cnf.mux(x[t + 1][i], p, u, y)
            if i < W - 1:
                nc = cnf.var()
                cnf.maj(nc, a, b, carry)
                carry = nc
    return cnf

def check_encoding():
    """Self-test: fix a small input in the CNF and compare with direct iteration."""
    B, N, W = 6, 20, 14
    for x0 in (33, 47, 63):
        cnf = build(B, N, W)
        # replace the 'stays high' clauses by unit clauses fixing the input
        base = CNF(); base.n = cnf.n
        base.clauses = [c for c in cnf.clauses if not (len(c) == W - B + 1 and all(l > 0 for l in c))]
        xvars = [[1 + 1 + t * W + i for i in range(W)] for t in range(N + 1)]
        for i in range(W):
            base.add(xvars[0][i] if (x0 >> i) & 1 else -xvars[0][i])
        yield base, xvars, x0, N, W

def main():
    cadical, b0, b1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 600
    tmp = tempfile.mkdtemp()
    # encoding self-test
    for base, xvars, x0, N, W in check_encoding():
        path = os.path.join(tmp, 'self.cnf'); base.write(path)
        out = subprocess.run([cadical, path], capture_output=True, text=True).stdout
        model = set()
        for line in out.splitlines():
            if line.startswith('v '):
                model.update(int(l) for l in line[2:].split() if int(l) > 0)
        v = x0
        for t in range(N + 1):
            got = sum(1 << i for i in range(W) if xvars[t][i] in model)
            assert got == v % (1 << W), (x0, t, got, v)
            v = (3 * v + 1) // 2 if v & 1 else v // 2
    print("# encoding self-test passed")
    print("# B inputs ticks wires vars clauses result conflicts seconds log2(conflicts)")
    for B in range(b0, b1 + 1):
        N, Wmax = exhaustive(B)
        W = Wmax + 1
        cnf = build(B, N, W)
        path = os.path.join(tmp, f'w{B}.cnf'); cnf.write(path)
        t0 = time.time()
        out = subprocess.run([cadical, '-t', str(limit), path], capture_output=True, text=True).stdout
        dt = time.time() - t0
        res = 'UNSAT' if 's UNSATISFIABLE' in out else ('SAT' if 's SATISFIABLE' in out else 'TIMEOUT')
        m = re.search(r'c conflicts:\s+(\d+)', out)
        conf = int(m.group(1)) if m else -1
        import math
        lg = math.log2(conf) if conf > 0 else 0
        print(B, 1 << (B - 1), N, W, cnf.n, len(cnf.clauses), res, conf, f"{dt:.1f}", f"{lg:.2f}", flush=True)
        if res != 'UNSAT':
            break

if __name__ == '__main__':
    main()
