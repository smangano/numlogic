"""Classify 'avoid these residues mod 2^m' weakenings of Collatz.

Nodes: residues mod 2^m, identified with their first m parities.  An orbit that
never visits a set F of residues is a path in the de Bruijn graph of order m
with the nodes of F deleted.  A cycle is expanding if 3^(odd nodes) > 2^(length).

The third argument C switches from the shortcut map T to the original map C
(n -> 3n+1 on odd n), which is the map of Section 4.5 of arXiv:2105.14697.

  A  no expanding cycle survives: log2(n) + table(n mod 2^m) is a ranking
     function for the orbits that avoid F.
  B  expanding cycles survive, but each is a whole strongly connected
     component: an orbit can only shadow one rational 2-adic cycle without
     a break, and a positive integer cannot do that forever.
  C  some component holds an expanding cycle and another cycle through it:
     the orbit may leave the shadow and come back.

Usage: classify.py m [max_set_size] [C]
"""
import sys, itertools, math
from localrank import parity_word, expanding

LOG3 = math.log2(3)
ODD_W = LOG3 - 1


def build_C(m):
    """Residue graph of the original map C: n -> n/2 or 3n+1."""
    M = 1 << m
    return {r: [(3 * r + 1) % M] if r & 1 else [r // 2, r // 2 + M // 2] for r in range(M)}


def build(m):
    word = [parity_word(r, m) for r in range(1 << m)]
    res_of = {w: r for r, w in enumerate(word)}
    succ = {}
    for r in range(1 << m):
        w = word[r]
        succ[r] = [res_of[(w >> 1) | (b << (m - 1))] for b in (0, 1)]
    return succ


def sccs(nodes, succ):
    index, low, on, stack, out, counter = {}, {}, set(), [], [], [0]
    def visit(v):
        work = [(v, iter(succ[v]))]
        index[v] = low[v] = counter[0]; counter[0] += 1
        stack.append(v); on.add(v)
        while work:
            u, it = work[-1]
            for x in it:
                if x not in nodes:
                    continue
                if x not in index:
                    index[x] = low[x] = counter[0]; counter[0] += 1
                    stack.append(x); on.add(x)
                    work.append((x, iter(succ[x])))
                    break
                if x in on:
                    low[u] = min(low[u], index[x])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[u])
                if low[u] == index[u]:
                    comp = []
                    while True:
                        x = stack.pop(); on.discard(x); comp.append(x)
                        if x == u:
                            break
                    out.append(comp)
    for v in nodes:
        if v not in index:
            visit(v)
    return out


def has_expanding_cycle(comp, succ):
    comp = set(comp)
    dist = {v: 0.0 for v in comp}
    for _ in range(len(comp) + 1):
        ch = False
        for v in comp:
            w = ODD_W if v & 1 else -1.0
            for x in succ[v]:
                if x in comp and dist[v] + w > dist[x] + 1e-9:
                    dist[x] = dist[v] + w
                    ch = True
        if not ch:
            return False
    return True


def classify(m, F, succ):
    nodes = set(range(1 << m)) - set(F)
    cls, shadows = "A", []
    for comp in sccs(nodes, succ):
        cs = set(comp)
        inner = sum(1 for v in comp for x in succ[v] if x in cs)
        if inner == 0:
            continue
        if not has_expanding_cycle(comp, succ):
            continue
        if inner == len(comp):          # the component is one simple cycle
            shadows.append(sorted(comp))
            if cls == "A":
                cls = "B"
        else:
            cls = "C"
    return cls, shadows


def main():
    m = int(sys.argv[1])
    size = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    use_C = len(sys.argv) > 3 and sys.argv[3] == "C"
    succ = build_C(m) if use_C else build(m)
    global ODD_W
    ODD_W = LOG3 if use_C else LOG3 - 1
    result = {}
    for s in range(0, size + 1):
        for F in itertools.combinations(range(1 << m), s):
            result[F] = classify(m, F, succ)
    # report minimal sets in class A or B (no proper subset already A or B)
    good = {F for F, (c, _) in result.items() if c != "C"}
    for F in sorted(good, key=lambda F: (len(F), F)):
        if any(set(G) < set(F) for G in good):
            continue
        c, sh = result[F]
        print(f"avoid {list(F)} mod {1 << m}: class {c}" + (f", shadowed cycles {sh}" if sh else ""))
    hard = [F for F in result if result[F][0] == "C" and len(F) == size]
    print(f"# sets of size {size}: {sum(1 for F in result if len(F) == size)} total, {len(hard)} in class C")
    if m <= 3:
        for F in sorted(result, key=lambda F: (len(F), F)):
            print("#", list(F), result[F][0])


if __name__ == "__main__":
    main()
