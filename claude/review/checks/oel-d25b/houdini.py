"""Direct control for D2.5b (PR 144): greatest inductive subset of ALL grammar atoms.

No search, no parents, no learning.  For a machine and an auxiliary fold, start
from every atom of the D2.4 grammar that holds at the start state, plus the goal
L <= R, and delete atoms falsified by a counter-model of preservation until none
is left (Houdini: Flanagan and Leino 2001).  Inductive conjunctions are closed
under union, so the result is the greatest inductive subset; the goal is provable
by SOME conjunction of grammar atoms (any number of clauses) iff it survives.
Usage: houdini.py corpus.json split [noaux|aux] [first] [count]
"""
import json, sys, time
from itertools import product
import z3

VECTORS = [v for v in product(range(-2, 3), repeat=3) if sum(map(abs, v)) <= 3 and 1 in map(abs, v)]
VISIBLE = [v for v in VECTORS if not v[2]]
AUX = [v for v in product((0, 1), (-1, 0, 1), (-1, 0, 1)) if v[1:] != (0, 0)]
BOUNDS = range(-2, 4)
GOAL = (-1, -1, 1, 0, 0, 0)          # R - L >= 0, every state


def atoms(vectors):
    return [(g, *v, m, d) for g in (-1, 0, 1) for v in vectors
            for m in (0, 2, 3) for d in (range(m) if m else BOUNDS)]


def val(atom, s, l, r, h):
    g, a, b, c, m, d = atom
    if g != -1 and g != s: return True
    v = a*l + b*r + c*h
    return (v % m == d) if m else (v >= d)


def sym(atom, l, r, h):
    g, a, b, c, m, d = atom
    v = a*l + b*r + c*h
    return (v % m == d) if m else (v >= d)


def greatest(task, aux, pool):
    s0, l0, r0 = task["start"]
    live = [a for a in pool if val(a, s0, l0, r0, 0)]
    if GOAL not in live: return None, 0
    l, r, h = z3.Ints("l r h")
    rounds = 0
    while True:
        changed = False
        for i, (q, f, g) in enumerate(task["rows"]):
            state, bit = divmod(i, 2)
            l2 = f[0]*l + f[1]*r + f[2]; r2 = g[0]*l + g[1]*r + g[2]
            h2 = aux[0]*h + aux[bit+1]
            while True:
                pre = [sym(a, l, r, h) for a in live if a[0] in (-1, state)]
                post = [a for a in live if a[0] in (-1, q)]
                s = z3.Solver(); s.set("timeout", 20000)
                s.add(*pre); s.add(z3.Or(*[z3.Not(sym(a, l2, r2, h2)) for a in post]))
                res = s.check(); rounds += 1
                if res == z3.unsat: break
                if res != z3.sat: return "unknown", rounds
                m = s.model(); L, R, H = (m.eval(x, model_completion=True).as_long() for x in (l, r, h))
                L2 = f[0]*L + f[1]*R + f[2]; R2 = g[0]*L + g[1]*R + g[2]; H2 = aux[0]*H + aux[bit+1]
                dead = {a for a in post if not val(a, q, L2, R2, H2)}
                assert dead
                if GOAL in dead: return None, rounds
                live = [a for a in live if a not in dead]; changed = True
        if not changed: return live, rounds


if __name__ == "__main__":
    corpus = json.load(open(sys.argv[1])); split = sys.argv[2]; mode = sys.argv[3]
    cases = [c for c in corpus["cases"] if c["split"] == split]
    first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    cases = cases[first:first + (int(sys.argv[5]) if len(sys.argv) > 5 else len(cases))]
    for c in cases:
        t0 = time.time(); task = c["task"]; helper = c["reference"]["aux"] != [0, 0, 0]
        out, rounds = greatest(task, (0, 0, 0), atoms(VISIBLE)); used = "none"
        if out is None and mode == "aux":
            for aux in AUX:
                out, k = greatest(task, aux, atoms(VECTORS)); rounds += k
                if out not in (None, "unknown"): used = str(aux); break
        status = "unknown" if out == "unknown" else ("proved" if out else "no")
        print(task["name"], c["size"], int(helper), status, used, len(out) if status == "proved" else 0,
              rounds, round(time.time() - t0, 2), flush=True)
