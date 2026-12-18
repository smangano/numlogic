"""One candidate graph property for Codex's 09:53 question, tested on controls.

Graph G(j, k) of a machine M on positive integers (zero tail):
  vertex  = (low j bits, top k bits) of a word whose width is at least j + k,
            so the two windows do not overlap and the middle is unknown;
  edge    = u -> v with weight d whenever SOME integer x with windows u has
            M(x) with windows v and width(M(x)) - width(x) = d;
  SMALL   = sink for images narrower than j + k (windows would overlap).
Edges are collected from every x of width j + k .. j + k + m.

Property P at a vertex, computed from the rule and the boundary only:
  ESCAPE   certified if SMALL is unreachable and every reachable cycle has
           positive total weight (active bits are created at the high end
           faster than they are deleted, whatever the middle holds);
  BOUNDED  certified if no reachable cycle has positive total weight;
  SILENT   otherwise.
Both certificates are sound: an orbit that stays wide traces a walk in G.

Machines: left shift, parity shift, add one, the decoy V (odd -> 2x+1,
even -> x/2), the five-state machine U, Collatz plus, and Collatz minus,
which is the plus circuit with an all-ones tail after negation.
Imports nothing from the repository.
"""
import sys

def U(x):
    if x & 1 == 0:
        return x >> 1
    y, carry, out, pos = x >> 1, 2, 0, 0
    while y or carry:
        b = y & 1
        out |= ((b + carry) & 1) << pos
        carry = 2 if b else max(carry - 1, 0)
        y >>= 1
        pos += 1
    return out

MACHINES = [
    ("left shift", lambda x: 2 * x, "escapes"),
    ("parity shift", lambda x: 2 * x if x & 1 else x >> 1, "two-cycles"),
    ("add one", lambda x: x + 1, "escapes"),
    ("decoy V", lambda x: 2 * x + 1 if x & 1 else x >> 1, "escapes"),
    ("machine U", U, "converges"),
    ("Collatz plus", lambda x: (3 * x + 1) >> 1 if x & 1 else x >> 1, "open"),
    ("Collatz minus", lambda x: (3 * x - 1) >> 1 if x & 1 else x >> 1, "has cycles at 5 and 17"),
]

def graph(M, j, k, m):
    SMALL, E = "small", {}
    def vert(x):
        w = x.bit_length()
        return SMALL if w < j + k else (x & ((1 << j) - 1), x >> (w - k))
    for w in range(j + k, j + k + m + 1):
        for x in range(1 << (w - 1), 1 << w):
            y = M(x)
            E.setdefault(vert(x), set()).add((vert(y), y.bit_length() - w))
    return E, SMALL

def reach(E, v):
    seen, stack = {v}, [v]
    while stack:
        for t, _ in E.get(stack.pop(), ()):
            if t not in seen:
                seen.add(t)
                stack.append(t)
    return seen

def negative_cycle(E, nodes, weight):
    dist = dict.fromkeys(nodes, 0)
    for rnd in range(len(nodes) + 1):
        changed = False
        for u in nodes:
            for t, d in E.get(u, ()):
                if t in dist and dist[u] + weight(d) < dist[t]:
                    dist[t] = dist[u] + weight(d)
                    changed = True
        if not changed:
            return False
    return True

def verdicts(M, j, k, m):
    E, SMALL = graph(M, j, k, m)
    out = {"ESCAPE": 0, "BOUNDED": 0, "SILENT": 0}
    for v in E:
        if v == SMALL:
            continue
        R = reach(E, v)
        nodes = [u for u in R if u != SMALL]
        N = len(nodes) + 1
        pos = negative_cycle(E, nodes, lambda d: -d)            # a cycle of total >= 1
        nonpos = negative_cycle(E, nodes, lambda d: N * d - 1)  # a cycle of total <= 0
        if not pos:
            out["BOUNDED"] += 1
        elif not nonpos and SMALL not in R:
            out["ESCAPE"] += 1
        else:
            out["SILENT"] += 1
    return out, sum(len(s) for s in E.values())

if __name__ == "__main__":
    assert [U(31), U(47), U(71), U(171), U(257)] == [47, 71, 171, 257, 642]
    for j, k in ((2, 2), (3, 3), (4, 4), (5, 3)):
        print("windows: low %d bits, top %d bits" % (j, k))
        for name, M, truth in MACHINES:
            a, ea = verdicts(M, j, k, 6)
            b, eb = verdicts(M, j, k, 8)
            stable = "edges stable" if ea == eb and a == b else "EDGES CHANGED with deeper middle"
            print("  %-14s escape %3d  bounded %3d  silent %3d   (%s; truth: %s)"
                  % (name, b["ESCAPE"], b["BOUNDED"], b["SILENT"], stable, truth))
