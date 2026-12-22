"""SAT search for a regular set that proves an orbit never repeats.

Modeled on the Busy Beaver finite-automata-reduction decider: look for a
regular set of configurations that is closed under the machine's step and
separates the start from what must be avoided.

Certificate for a start x0 with x1 = F(x0):
  a DFA L with n states, read low bit first, insensitive to high zeros, with
    (a) x1 in L and x0 not in L,
    (b) x in L  implies  F(x) in L          (closed under the step),
    (c) F is one-to-one on L together with x0   (skipped with --perm when F
        is already proved one-to-one on all naturals).
Then the orbit of x0 never repeats: if F^a(x0) = F^b(x0) with a < b, peel a
steps off with (c) to get x0 = F^(b-a)(x0), which lies in L by (a) and (b),
against x0 not in L.  An orbit that never repeats is unbounded.

Usage: far.py CODE X0 N [--perm] [--cadical PATH] [--time SECONDS] [--seed S]
Prints SAT with the DFA as JSON, UNSAT, or UNKNOWN.
"""
import sys, json, subprocess, tempfile, os, argparse
from mach import rows_of, tick


class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def add(self, *lits):
        self.cl.append(lits)
    def write(self, path):
        with open(path, "w") as fh:
            fh.write(f"p cnf {self.n} {len(self.cl)}\n")
            for c in self.cl:
                fh.write(" ".join(map(str, c)) + " 0\n")


def bits_of(x, pad):
    return [(x >> i) & 1 for i in range(x.bit_length() + pad)]


def encode(rows, x0, n, perm):
    c = CNF()
    S = range(n)
    d = [[[c.var() for t in S] for b in (0, 1)] for s in S]
    acc = [c.var() for s in S]
    for s in S:
        for b in (0, 1):
            c.add(*d[s][b])
            for t in S:
                for u in range(t + 1, n):
                    c.add(-d[s][b][t], -d[s][b][u])
                if t > 2 * s + b + 1:            # weak breadth-first numbering
                    c.add(-d[s][b][t])
        for t in S:                              # high zeros do not matter
            c.add(-d[s][0][t], -acc[s], acc[t])
            c.add(-d[s][0][t], acc[s], -acc[t])

    def member(x, positive):
        cur = [c.var() for s in S]
        c.add(cur[0])
        for b in bits_of(x, 0):
            nxt = [c.var() for s in S]
            for s in S:
                for t in S:
                    c.add(-cur[s], -d[s][b][t], nxt[t])
            cur = nxt
        for s in S:
            c.add(-cur[s], acc[s] if positive else -acc[s])

    x1 = tick(rows, x0)
    member(x1, True)
    member(x0, False)

    # (b) closure.  Node (q, s, t, z): scanner state, L-state on x, L-state on
    # the emitted word so far, zeros just read (capped at 2).
    R = {}
    def r(*k):
        v = R.get(k)
        if v is None:
            v = R[k] = c.var()
        return v
    for b in (0, 1):
        q, _ = rows[b]
        for s in S:
            c.add(-d[0][b][s], r(q, s, 0, 1 - b))
    for q in range(3):
        for s in S:
            for t in S:
                for z in range(3):
                    here = r(q, s, t, z)
                    for b in (0, 1):
                        q2, o = rows[2 * q + b]
                        z2 = min(z + 1, 2) if b == 0 else 0
                        for s2 in S:
                            for t2 in S:
                                c.add(-here, -d[s][b][s2], -d[t][o][t2], r(q2, s2, t2, z2))
                c.add(-r(q, s, t, 2), -acc[s], acc[t])

    if not perm:
        # (c) one-to-one on L.  Two inputs read in step with equal emissions
        # (the dropped first emission is free).  diff = inputs differ so far.
        I = {}
        def i2(*k):
            v = I.get(k)
            if v is None:
                v = I[k] = c.var()
            return v
        for b1 in (0, 1):
            for b2 in (0, 1):
                q1, q2 = rows[b1][0], rows[b2][0]
                z = 1 if (b1 == 0 and b2 == 0) else 0
                for s1 in S:
                    for s2 in S:
                        c.add(-d[0][b1][s1], -d[0][b2][s2], i2(q1, q2, s1, s2, int(b1 != b2), z))
        for q1 in range(3):
            for q2 in range(3):
                for s1 in S:
                    for s2 in S:
                        for df in (0, 1):
                            for z in range(3):
                                here = i2(q1, q2, s1, s2, df, z)
                                for b1 in (0, 1):
                                    for b2 in (0, 1):
                                        p1, o1 = rows[2 * q1 + b1]
                                        p2, o2 = rows[2 * q2 + b2]
                                        if o1 != o2:
                                            continue
                                        z2 = min(z + 1, 2) if (b1 == 0 and b2 == 0) else 0
                                        df2 = int(df or b1 != b2)
                                        for t1 in S:
                                            for t2 in S:
                                                c.add(-here, -d[s1][b1][t1], -d[s2][b2][t2],
                                                      i2(p1, p2, t1, t2, df2, z2))
                            c.add(-i2(q1, q2, s1, s2, 1, 2), -acc[s1], -acc[s2])
        # no y in L other than x0 with F(y) = F(x0)
        w = bits_of(x0, 0)
        J = {}
        def j(*k):
            v = J.get(k)
            if v is None:
                v = J[k] = c.var()
            return v
        m = len(w)
        def xbit(i):
            return w[i] if i < m else 0
        # node (i, qx, qy, sy, diff, z): i = bits consumed (capped at m+2)
        for b2 in (0, 1):
            for s2 in S:
                c.add(-d[0][b2][s2], j(1, rows[xbit(0)][0], rows[b2][0], s2,
                                       int(b2 != xbit(0)), 1 if b2 == 0 else 0))
        # forward closure over reachable (i, qx) pairs, which are determined
        qx = rows[xbit(0)][0]
        i = 1
        seen = set()
        while (i, qx) not in seen:
            seen.add((i, qx))
            b1 = xbit(i)
            p1, o1 = rows[2 * qx + b1]
            inext = min(i + 1, m + 3)
            for qy in range(3):
                for sy in S:
                    for df in (0, 1):
                        for z in range(3):
                            here = j(i, qx, qy, sy, df, z)
                            for b2 in (0, 1):
                                p2, o2 = rows[2 * qy + b2]
                                if o1 != o2:
                                    continue
                                z2 = min(z + 1, 2) if b2 == 0 else 0
                                df2 = int(df or b1 != b2)
                                for ty in S:
                                    c.add(-here, -d[sy][b2][ty], j(inext, p1, p2, ty, df2, z2))
                            if i >= m + 2 and df == 1 and z == 2:
                                c.add(-here, -acc[sy])
            qx = p1
            i = inext
    return c, d, acc


def run(rows, x0, n, perm, cadical, limit, seed):
    c, d, acc = encode(rows, x0, n, perm)
    fd, path = tempfile.mkstemp(suffix=".cnf")
    os.close(fd)
    c.write(path)
    cmd = [cadical, "-q", f"--seed={seed}"]
    if limit:
        cmd += ["-t", str(limit)]
    out = subprocess.run(cmd + [path], capture_output=True, text=True).stdout
    os.unlink(path)
    if "s UNSATISFIABLE" in out:
        return "UNSAT", None
    if "s SATISFIABLE" not in out:
        return "UNKNOWN", None
    true = set()
    for line in out.splitlines():
        if line.startswith("v "):
            true.update(int(t) for t in line.split()[1:] if int(t) > 0)
    delta = [[next(t for t in range(n) if d[s][b][t] in true) for b in (0, 1)] for s in range(n)]
    return "SAT", {"delta": delta, "accept": [int(acc[s] in true) for s in range(n)]}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("code", type=int); ap.add_argument("x0", type=int); ap.add_argument("n", type=int)
    ap.add_argument("--perm", action="store_true")
    ap.add_argument("--cadical", default="cadical")
    ap.add_argument("--time", type=int, default=0)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    status, cert = run(rows_of(a.code), a.x0, a.n, a.perm, a.cadical, a.time, a.seed)
    print(status, json.dumps({"code": a.code, "x0": a.x0, "n": a.n, "perm": a.perm, "cert": cert}), flush=True)
