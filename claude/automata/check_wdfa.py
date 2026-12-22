"""Independent all-length checker for a priced-automaton certificate.

Written separately from wdfa.py: it imports only the lab's table decoder
(claude/machines/show.py), uses exact integers, and explores the product by
its own rules.

Certificate: DFA `dfa` (dfa[2*s+b] = next state), integer prices
price[2*s+b] >= 1, end charges end[s] >= 0, gap g.
    P(x) = prices along the canonical word of x (low bit first) + end charge.
Claim: P(F^g(x)) <= P(x) for every natural x.

Method.  Feed x and then zeros through g scanner copies.  Copy i's first
emission is discarded.  Keep the running value
    D = (price of the image bits emitted so far) - (price of the x bits read).
The canonical word of x stops at its top one and so does that of the
image, so the walk must guess both tops:
  source phase 0 = more ones of x to come, 1 = top one already read;
  image  phase 0 = more ones to come, 1 = top one already emitted.
In phase 0 every bit is priced as it passes.  Zeros that turn out to lie
above the top must not be priced, so on each side the guess "this one is
the top" is taken at a one, and the end charge is applied there.
A walk is complete when both phases are 1 and 3g+2 zeros have followed the
top of x (all copies are silent by then); it is void if a one appears after
a guessed top.  The claim holds iff no complete walk has D > 0.  Longest
walks are found by Bellman-Ford; a value that still improves after as many
rounds as there are nodes, on a node that can reach completion, is a gain
cycle and refutes the claim.

Usage: check_wdfa.py 'JSON line printed after FOUND'   (floats must be integral)
"""
import sys, json
sys.path.insert(0, "../machines")
sys.path.insert(0, "claude/machines")
from show import dec, step


def check(code, g, dfa, price, end, brute_bits=16):
    n = len(end)
    assert len(dfa) == 2 * n == len(price)
    assert all(isinstance(v, int) for v in price + end)
    assert all(v >= 1 for v in price) and all(v >= 0 for v in end)
    T = dec(code, 3)
    for q in range(3):                       # silent after two zeros, from any state
        a = T[q, 0][0]; b = T[a, 0][0]
        assert T[b, 0][1] == 0 and T[T[b, 0][0], 0][1] == 0
    FLUSH = 3 * g + 2

    def P(x):
        s = tot = 0
        for i in range(x.bit_length()):
            b = (x >> i) & 1
            tot += price[2 * s + b]
            s = dfa[2 * s + b]
        return tot + end[s]

    # brute force first
    for x in range(1 << brute_bits):
        y = x
        for _ in range(g):
            y = step(T, 3, y)
        assert P(y) <= P(x), ("brute", x)
        assert P(x) >= x.bit_length()

    # node = (copies, fresh, a, sp, b, ip, zeros)
    #   copies: tuple of g scanner states;  fresh: tuple of g flags "has not read yet"
    #   a: DFA state on x (None once sp = 1);  b: DFA state on image (None once ip = 1)
    def moves(node, bit):
        copies, fresh, a, sp, b, ip, zeros = node
        if sp == 1 and bit == 1:
            return
        copies = list(copies); fresh = list(fresh)
        sig = bit
        for i in range(g):
            if sig is None:
                break
            nq, out = T[copies[i], sig]
            was_fresh = fresh[i]
            copies[i] = nq; fresh[i] = False
            sig = None if was_fresh else out
        copies = tuple(copies); fresh = tuple(fresh)
        src = []
        if sp == 1:
            src.append((None, 1, 0, min(zeros + 1, FLUSH)))
        else:
            na = dfa[2 * a + bit]
            src.append((na, 0, -price[2 * a + bit], 0))
            if bit == 1:
                src.append((None, 1, -price[2 * a + bit] - end[na], 0))
        img = []
        if sig is None:
            img.append((b, ip, 0))
        elif ip == 1:
            if sig == 1:
                return
            img.append((None, 1, 0))
        else:
            nb = dfa[2 * b + sig]
            img.append((nb, 0, price[2 * b + sig]))
            if sig == 1:
                img.append((None, 1, price[2 * b + sig] + end[nb]))
        for (na, nsp, w1, nz) in src:
            for (nb, nip, w2) in img:
                yield (copies, fresh, na, nsp, nb, nip, nz), w1 + w2

    start = {}
    c0 = ((0,) * g, (True,) * g)
    start[c0 + (0, 0, 0, 0, 0)] = 0                    # x > 0, image > 0
    start[c0 + (None, 1, 0, 0, 0)] = -end[0]           # x = 0
    start[c0 + (0, 0, None, 1, 0)] = end[0]            # image = 0
    start[c0 + (None, 1, None, 1, 0)] = 0              # both 0
    # reachable set and edges
    nodes = set(start)
    todo = list(start)
    edges = []
    while todo:
        u = todo.pop()
        for bit in (0, 1):
            for v, w in moves(u, bit):
                edges.append((u, v, w))
                if v not in nodes:
                    nodes.add(v); todo.append(v)
    done = {u for u in nodes if u[3] == 1 and u[5] == 1 and u[6] == FLUSH}
    # nodes that can reach completion
    back = {}
    for u, v, w in edges:
        back.setdefault(v, []).append(u)
    live = set(done); todo = list(done)
    while todo:
        v = todo.pop()
        for u in back.get(v, ()):
            if u not in live:
                live.add(u); todo.append(u)
    edges = [(u, v, w) for (u, v, w) in edges if u in live and v in live]
    best = {u: d for u, d in start.items() if u in live}
    for rnd in range(len(live) + 2):
        changed = False
        for u, v, w in edges:
            if u in best and best[u] + w > best.get(v, -10**18):
                best[v] = best[u] + w
                changed = True
        if not changed:
            break
    else:
        raise AssertionError("gain cycle: the price can rise without bound")
    top = max(best[u] for u in done if u in best)
    assert top <= 0, ("rise", top)
    return {"nodes": len(nodes), "live": len(live), "edges": len(edges), "max_change": top,
            "max_price": max(price), "bound": "width(F^t x) <= max(P(x), P(F x), ...)"}


if __name__ == "__main__":
    j = json.loads(sys.argv[1])
    n = j["n"]
    sol = [round(v) for v in j["sol"]]
    assert all(abs(a - b) < 1e-9 for a, b in zip(sol, j["sol"]))
    print("VALID", check(j["code"], j["g"], j["dfa"], sol[:2 * n], sol[2 * n:]))
