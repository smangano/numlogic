"""Direct CNF encoding of the copy-register (DWA) certificate template of dwa.py.

Usage: dwasat.py SYSTEM n K KC mode seconds jobs [solver]
Runs `jobs` copies of the SAT solver with different seeds; the first answer wins.
"""
import sys, os, time, json, subprocess, tempfile, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dwa import SYSTEMS, SWAPS, LEAD, verify


class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []
        self.T = self.new()                       # constant true
        self.cl.append((self.T,))
    def new(self):
        self.nv += 1
        return self.nv
    def add(self, *lits):
        out = []
        for l in lits:
            if l == self.T:
                return
            if l == -self.T:
                continue
            out.append(l)
        self.cl.append(tuple(out))
    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.cl)}\n")
            f.write("".join(" ".join(map(str, c)) + " 0\n" for c in self.cl))


def build(system, n, K, KC, mode, symmetry=True):
    rules = SYSTEMS[system]
    c = CNF()
    S = n
    TRUE, FALSE = c.T, -c.T
    Tm = {x: [[c.new() for s in range(n+1)] for j in range(n)] for x in "abefg"}
    for x in "abefg":
        Tm[x].append([FALSE]*n + [TRUE])          # sink row
        for j in range(n):
            c.add(*Tm[x][j])
            for s in range(n+1):
                for s2 in range(s):
                    c.add(-Tm[x][j][s], -Tm[x][j][s2])

    def unary(width, fixed=None):
        """u[k] means value >= k, for k = 0..width (+1 sentinel false)."""
        if fixed is not None:
            return [TRUE if k <= fixed else FALSE for k in range(width+2)]
        u = [TRUE] + [c.new() for _ in range(width)] + [FALSE]
        for k in range(2, width+1):
            c.add(-u[k], u[k-1])
        return u
    def ge(u, k):
        return TRUE if k <= 0 else (u[k] if k < len(u) else FALSE)

    W = {x: [unary(K) for j in range(n)] + [unary(K, 0)] for x in "abefg"}
    kap = [unary(KC) for j in range(n)] + [unary(KC, 0)]
    markers = sorted({r[1] for r in rules} | {r[3] for r in rules})
    St = {}
    for i, mk in enumerate(markers):
        St[mk] = [TRUE if j == 0 else FALSE for j in range(n)] if i == 0 else [c.new() for j in range(n)]
        if i:
            c.add(*St[mk])
            for j in range(n):
                for j2 in range(j):
                    c.add(-St[mk][j], -St[mk][j2])
    if symmetry:
        for j in range(1, n):
            c.add(*([Tm[x][i][j] for x in "abefg" for i in range(j)] + [St[mk][j] for mk in markers[1:]]))

    cache = {}
    def table(word, withk):
        """End[j][s] (over-approximate one-hot) and exact unary Sum[j] for reading word from its right end."""
        key = (word, withk)
        if key in cache:
            return cache[key]
        if word == "":
            End = [[TRUE if s == j else FALSE for s in range(n+1)] for j in range(n+1)]
            Sum = [kap[j] if withk else unary(0, 0) for j in range(n+1)]
            width = KC if withk else 0
        else:
            x, rest = word[-1], word[:-1]
            pEnd, pSum, pw = table(rest, withk)
            width = pw + K
            End, Sum = [], []
            for j in range(n):
                e = [c.new() for s in range(n+1)]
                for m in range(n+1):
                    for s in range(n+1):
                        if pEnd[m][s] != FALSE:
                            c.add(-Tm[x][j][m], -pEnd[m][s], e[s])
                End.append(e)
                u = unary(width)
                for m in range(n+1):
                    for k in range(1, width+1):
                        for a in range(0, k):          # u>=k -> A>=a+1 or B>=k-a
                            c.add(-u[k], -Tm[x][j][m], ge(W[x][j], a+1), ge(pSum[m], k-a))
                        for a in range(0, k+1):        # A>=a and B>=k-a -> u>=k
                            c.add(-Tm[x][j][m], -ge(W[x][j], a), -ge(pSum[m], k-a), u[k])
                Sum.append(u)
            End.append([FALSE]*n + [TRUE])
            Sum.append(unary(width, 0))
        cache[key] = (End, Sum, width)
        return cache[key]

    def compare(conds, El, Sl, Er, Sr, wr, strict=None):
        """Under conds: right end register equals left one or is constant; left sum >= right sum (+1 if strict lit)."""
        neg = [-x for x in conds]
        if El is not None:
            for s in range(n+1):
                for s2 in range(n):
                    if s != s2:
                        c.add(*neg, -El[s], -Er[s2])
        for k in range(1, wr+1):
            c.add(*neg, -ge(Sr, k), ge(Sl, k))
        if strict is not None:
            for k in range(0, wr+1):
                c.add(*neg, -strict, -ge(Sr, k), ge(Sl, k+1))

    for l, r in SWAPS:
        El, Sl, _ = table(l, False); Er, Sr, wr = table(r, False)
        for j in range(n):
            compare([], El[j], Sl[j], Er[j], Sr[j], wr)
    for l, r in LEAD:
        _, Sl, _ = table(l, True); _, Sr, wr = table(r, True)
        for j in range(n):
            compare([], None, Sl[j], None, Sr[j], wr)
    stricts = []
    for l, ml, r, mr in rules:
        b = c.new(); stricts.append(b)
        El, Sl, _ = table(l, False); Er, Sr, wr = table(r, False)
        for j in range(n):
            for j2 in range(n):
                if ml == mr and j != j2:
                    continue
                compare([St[ml][j], St[mr][j2]], El[j], Sl[j], Er[j2], Sr[j2], wr, b)
    if mode == "all":
        for b in stricts:
            c.add(b)
    elif mode == "any":
        c.add(*stricts)
    else:
        c.add(stricts[int(mode)])
    return c, dict(Tm=Tm, W=W, kap=kap, St=St, stricts=stricts, markers=markers)


def decode(model, v, n, c):
    val = lambda l: (l == c.T) or (l != -c.T and model[abs(l)] == (l > 0))
    num = lambda u: max(k for k in range(len(u)-1) if val(u[k]))
    return dict(
        n=n,
        t={x: [next(s for s in range(n+1) if val(v["Tm"][x][j][s])) for j in range(n)] for x in "abefg"},
        w={x: [num(v["W"][x][j]) for j in range(n)] for x in "abefg"},
        kap=[num(v["kap"][j]) for j in range(n)],
        start={mk: next(j for j in range(n) if val(v["St"][mk][j])) for mk in v["markers"]},
        strict=[int(val(b)) for b in v["stricts"]],
    )


def solve(system, n, K, KC, mode, seconds, jobs, solver="cadical", tag=""):
    c, v = build(system, n, K, KC, mode)
    d = tempfile.mkdtemp(prefix="dwasat-", dir=os.path.join(os.path.dirname(os.path.abspath(__file__)), "runs"))
    path = os.path.join(d, "f.cnf")
    c.write(path)
    procs = []
    for i in range(jobs):
        if solver == "cadical":
            cmd = ["cadical", "-q", f"--seed={i}", "-t", str(int(seconds)), path]
            if i % 3 == 1: cmd.insert(1, "--sat")
            if i % 3 == 2: cmd.insert(1, "--unsat")
        else:
            cmd = ["kissat", "-q", f"--seed={i}", f"--time={int(seconds)}", path]
        procs.append(subprocess.Popen(cmd, stdout=open(os.path.join(d, f"o{i}"), "w"), stderr=subprocess.DEVNULL))
    t0 = time.time(); status = "UNKNOWN"; sol = None
    while procs and status == "UNKNOWN":
        time.sleep(0.2)
        for i, p in enumerate(procs):
            rc = p.poll()
            if rc is None:
                continue
            if rc == 20:
                status = "UNSAT"
            elif rc == 10:
                status = "SAT"
                model = {}
                for line in open(os.path.join(d, f"o{procs.index(p)}")):
                    if line.startswith("v"):
                        for tok in line.split()[1:]:
                            x = int(tok)
                            if x: model[abs(x)] = x > 0
                sol = decode(model, v, n, c)
                verify(system, sol)
            if status != "UNKNOWN":
                break
        if all(p.poll() is not None for p in procs):
            break
    for p in procs:
        if p.poll() is None:
            p.kill()
    os.remove(path)
    return status, time.time() - t0, sol, (c.nv, len(c.cl))


if __name__ == "__main__":
    a = sys.argv[1:]
    system, n, K, KC, mode, seconds, jobs = a[0], int(a[1]), int(a[2]), int(a[3]), a[4], float(a[5]), int(a[6])
    solver = a[7] if len(a) > 7 else "cadical"
    status, dt, sol, size = solve(system, n, K, KC, mode, seconds, jobs, solver)
    print(json.dumps(dict(system=system, n=n, K=K, KC=KC, mode=mode, status=status, seconds=round(dt, 1),
                          vars=size[0], clauses=size[1], sol=sol)), flush=True)
