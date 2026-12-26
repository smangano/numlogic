"""A replayable rank certificate for all completions of D at cut 27.

Run with python3 -B experiments/SmallMachine1494CutInvariant.py.
Use --write FILE to save the certificate as JSON, --check FILE to verify
it without the generator. --b-height H instead checks the finite prefix
of boundary B through H. B grows rapidly. Try 48 for a small example.

Each vertex is a phase and a block immediately below the cut. The proof
contains only two signed ranks per layer (arrays in phase/block order).
On each edge the rank strictly increases unless both ends have rank 0.
Hence a walk closing after ANY number of laps uses only zero vertices.
The first rank allows all lower states. Dropping the lowest bit projects
a closed walk at the next height into this graph. Thus the children of
the zero vertices cover every possible deeper completion. The second
rank restricts the bottom to A at this height only. The checker verifies
periodicity on its remaining vertices by following 48 transitions.

The generator lifts and renumbers edges of the preceding graph. The
verifier uses no such edges. It starts from actual integers and evaluates
the entire block at each candidate directly from machine number 1494.
No ranks or graph counts are trusted. A last empty free layer certifies
all greater heights. A nonempty last layer makes no such prediction.
"""
import argparse
import json
from pathlib import Path

# Minimum of D from the period-48 witness, and minimum of C02.
D = 0x1628D6BCF78DF998DA6B6517C583F76F63DA37D333A5B0D2EE8331869F10836
C02 = 0x2C51AD79EF1BF331B4D6CA2F8B07EEDED559


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def scan(q, v, h):
    """h emissions as an integer, low bit first, with the final state."""
    y = 0
    for i in range(h):
        digit = (1494 // (6 ** (2*q + ((v >> i) & 1)))) % 6
        q, e = divmod(digit, 2)
        y |= e << i
    return q, y


def problem(b_height):
    """Derive the boundary independently of any saved traces or strip data."""
    seed, p, cut = (C02, 24, 48) if b_height else (D, 48, 27)
    rows, trace = [], []
    x = seed
    for _ in range(p):
        rows.append(x)
        q, _ = scan(0, x, cut)
        end, y = scan(0, x, x.bit_length()+2)
        require(end == 0, "nonzero trailing state")
        trace.append((q, (y >> cut) & 1))
        x = y >> 1
    require(x == seed and len(set(rows)) == p, "integer witness did not close")
    require(any(q != 0 for q, _ in trace), "height zero needs checking")
    return rows, trace


# Generator. Negative ranks remove sources, positive ranks remove sinks.
def ranks(graph):
    n = len(graph)
    incoming = [[] for _ in graph]
    outgoing = [[] for _ in graph]
    for v, row in enumerate(graph):
        for e in row:
            if e >= 0:
                w = e // 2
                outgoing[v].append(w)
                incoming[w].append(v)
    rank = [0]*n
    for sign, before, after in ((-1, incoming, outgoing), (1, outgoing, incoming)):
        count = [sum(rank[w] == 0 for w in ns) for ns in before]
        queue = [v for v in range(n) if not rank[v] and not count[v]]
        for i, v in enumerate(queue):
            rank[v] = sign*(n-i)
            for w in after[v]:
                if not rank[w]:
                    count[w] -= 1
                    if not count[w]:
                        queue.append(w)
    return rank


def generate(trace, limit):
    # A present transition holds twice the destination index plus the low
    # emission. This is exactly the destination index after one more lift.
    g = [[-1]*3 for _ in trace]
    for t, (q, e) in enumerate(trace):
        g[t][q] = 2*((t+1) % len(trace)) + e
    proof = []
    for _ in range(limit):
        extended = []
        for a, b, c in g:
            extended.append((2*a, 2*c+1, 2*a+1))
            extended.append((2*b+1, 2*a, 2*a))
        free = ranks(extended)
        live = [v for v, r in enumerate(free) if r == 0]
        index = dict(zip(live, range(len(live))))
        g = [[2*index[e//2] + e%2 if e//2 in index else -1
              for e in extended[v]] for v in live]
        bottom = ranks([row[:1] for row in g])
        proof.append([free, bottom])
        if not live:
            break
    return proof


# Verifier. No calls to ranks(), generate() or graph pruning.
def rank_table(vertices, scores):
    require(len(scores) == len(vertices), "wrong rank count")
    require(all(type(s) is int for s in scores), "non-integer rank")
    return dict(zip(vertices, scores))


def check_edge(rank, v, w):
    r, s = rank[v], rank[w]
    require(r < s or r == s == 0, f"bad ranks at {v} -> {w}")


def verify(proof, b_height):
    rows, trace = problem(b_height)
    p = len(trace)
    require(len(proof) == (b_height or 51), "wrong number of layers")
    live = [(t, 0) for t in range(p)]
    candidates = edges = bottom_edges = 0
    hits = []
    for h, (first, second) in enumerate(proof, 1):
        vertices = [(t, 2*x+d) for t, x in live for d in (0, 1)]
        candidates += len(vertices)
        free = rank_table(vertices, first)
        live = [v for v in vertices if free[v] == 0]
        bottom = rank_table(live, second)
        successor = {}
        for v in vertices:
            t, x = v
            state, bit = trace[t]
            for q in range(3):
                end, output = scan(q, x, h)
                if end != state:
                    continue
                w = ((t+1) % p, (output >> 1) | (bit << (h-1)))
                if w not in free:
                    # Its prefix cannot occur in a closed walk by induction.
                    continue
                edges += 1
                check_edge(free, v, w)
                if q == 0 and v in bottom and w in bottom:
                    bottom_edges += 1
                    check_edge(bottom, v, w)
                    successor[v] = w

        for v, r in bottom.items():
            if r:
                continue
            w = v
            for _ in range(48):
                require(w in successor, "missing A transition")
                w = successor[w]
            require(w == v, "A return fails at 48 ticks")
            t, x = v
            if not b_height:
                require(h == 27 and x == rows[t] % (1 << 27), "other D completion")
            if t == 0:
                hits.append((h, hex(x)))
    print("layers, candidates, free edges, A edges:", len(proof), candidates, edges, bottom_edges)
    print("last free vertices:", len(live))
    print("phase-zero A returns (height, block):", hits)
    if not b_height:
        require(not live and len(hits) == 1, "D certificate incomplete")
        print("D cut 27: the only completion at any height is D.")
    else:
        print("B: every completion through height", b_height, "has period dividing 48.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path)
    group.add_argument("--check", type=Path)
    parser.add_argument("--b-height", type=int, default=0, metavar="H")
    args = parser.parse_args()
    require(args.b_height >= 0, "negative height")
    if args.check:
        proof = json.loads(args.check.read_text())
    else:
        _, trace = problem(args.b_height)
        proof = generate(trace, args.b_height or 51)
    verify(proof, args.b_height)
    if args.write:
        args.write.write_text(json.dumps(proof, separators=(',', ':')) + '\n')


if __name__ == "__main__":
    main()
