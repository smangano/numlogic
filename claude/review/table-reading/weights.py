"""All-input check that a state-aware weight never rises.

A weight is given by a finite automaton A read low bit first on the shortest
binary word of x, a price for each (state, bit) and a charge for the state
after the last bit:  P(x) = sum of prices + end charge.  Every price is at
least 1, so P(x) >= bit length of x.

Claim checked:  P(F^g(x)) <= P(x) for every natural x.

If it holds, every orbit is bounded by the largest P among its first g
values, so it visits finitely many values and eventually repeats.

Method.  Run g copies of the scanner in series on x followed by zeros (each
copy drops its first emission), and run A on x and on the last copy's
output.  The price of F^g(x) must stop at its highest 1, so the walk guesses
which emitted 1 is the last (or that there is none) and dies if another 1
arrives.  Edge weight = image price - source price.  A longest-path
computation over the finite product then bounds P(F^g(x)) - P(x) over all
inputs of all lengths.  Any reachable cycle with positive weight, or any
legal ending with positive total, refutes the claim.

Run:  python3 -B claude/review/table-reading/weights.py
"""
import itertools

NEG = float("-inf")


def tick(rows, x):
    q = v = 0
    for i in range(x.bit_length() + 2):
        q, o = rows[2*q + ((x >> i) & 1)]
        if i and o:
            v |= 1 << (i-1)
    return v


def price(w, x):
    s, total = w["init"], 0
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        total += w["price"][s][b]
        s = w["step"][s][b]
    return total + w["end"][s]


def scanner_weight(rows, price_, end):
    """A = the scanner's own three states."""
    return {"init": 0, "step": [[rows[2*q][0], rows[2*q+1][0]] for q in range(3)],
            "price": price_, "end": end}


def check(rows, w, gap):
    assert all(p >= 1 for row in w["price"] for p in row)
    for q in range(3):                      # silent tail, as in the lab
        a = rows[2*q][0]
        b = rows[2*a][0]
        assert rows[2*b][1] == 0
    # node = (layers..., image state, mode, source state, ended)
    # layer state -1 = waiting for its first input.
    # mode 0 = still pricing the image, 1 = last 1 already guessed.
    def advance(node, bit, data):
        layers, img, mode, src = node
        weight = 0
        if data:
            weight -= w["price"][src][bit]
            src = w["step"][src][bit]
        wire = bit
        new = []
        for q in layers:
            if wire is None:
                new.append(q)
                continue
            dest, out = rows[2*max(q, 0) + wire]
            new.append(dest)
            wire = None if q < 0 else out
        outs = []
        if wire is None:
            outs.append(((tuple(new), img, mode, src), weight))
        elif mode == 1:
            if wire == 0:                    # a later 1 contradicts the guess
                outs.append(((tuple(new), img, 1, src), weight))
        else:
            add = w["price"][img][wire]
            nxt = w["step"][img][wire]
            outs.append(((tuple(new), nxt, 0, src), weight + add))
            if wire == 1:                    # guess: this is the highest 1
                outs.append(((tuple(new), nxt, 1, src),
                             weight + add + w["end"][nxt]))
        return outs

    root0 = ((-1,)*gap, w["init"], 0, w["init"])
    # guess "the image is 0": its price is the end charge at the initial state
    root1 = ((-1,)*gap, w["init"], 1, w["init"])
    best = {(root0, 1): 0, (root1, 1): w["end"][w["init"]]}
    # longest paths over data bits; key also records "last data bit was 1"
    edges = {}
    frontier = list(best)
    while frontier:
        key = frontier.pop()
        node, _ = key
        edges[key] = []
        for bit in (0, 1):
            for nxt, wt in advance(node, bit, True):
                k2 = (nxt, bit)
                edges[key].append((k2, wt))
                if k2 not in best:
                    best[k2] = NEG
                    frontier.append(k2)
    best = {k: (best[k] if k in ((root0, 1), (root1, 1)) else NEG) for k in best}
    for round_ in range(len(best) + 1):
        changed = False
        for key, outs in edges.items():
            if best[key] == NEG:
                continue
            for k2, wt in outs:
                if best[key] + wt > best[k2]:
                    best[k2] = best[key] + wt
                    changed = True
        if not changed:
            break
    else:
        return False, "a cycle of the product gains weight", len(best)
    worst = NEG
    for (node, last), value in best.items():
        if last != 1 or value == NEG:
            continue                         # words end in 1 (or are empty)
        value -= w["end"][node[3]]
        states = [(node, value)]
        for _ in range(2*gap + 2):
            states = [(n2, v + wt) for n, v in states
                      for n2, wt in advance(n, 0, False)]
        for n, v in states:
            if n[2] == 1:
                worst = max(worst, v)
    return worst <= 0, f"largest P(F^{gap}(x)) - P(x) = {worst}", len(best)


CLAIMS = {
    23649: dict(rows=[(1, 1), (2, 1), (1, 0), (0, 1), (0, 0), (1, 1)],
                price=[[2, 1], [3, 1], [2, 1]], end=[0, 1, 2], gap=1),
}

if __name__ == "__main__":
    for m, c in CLAIMS.items():
        w = scanner_weight(c["rows"], c["price"], c["end"])
        ok, detail, n = check(c["rows"], w, c["gap"])
        print(m, "all inputs:", "holds" if ok else "FAILS", "|", detail,
              "|", n, "product states")
        bad = 0
        top = NEG
        for x in range(1 << 16):
            y = x
            for _ in range(c["gap"]):
                y = tick(c["rows"], y)
            d = price(w, y) - price(w, x)
            top = max(top, d)
            bad += d > 0
        print("   direct test below 2^16: violations", bad, "| largest change", top)
