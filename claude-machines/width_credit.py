"""Generate finite corrections to word length for the Lean cycling checker.

Run with --lean for the certificate file, or without it for size statistics.
Only the search depths are supplied. The product graph, charges and minimized
automaton are reconstructed here from the six digits of each table code.
"""
import argparse
from collections import deque

from show import dec

DEPTH = {
    2574: 1, 3510: 5, 9270: 8, 9819: 1, 9825: 1, 10239: 1,
    14025: 1, 14036: 5, 14246: 5, 15867: 5, 18021: 8, 28718: 5,
    33147: 3, 33153: 3, 44252: 3, 44265: 1, 44481: 1,
}


def charges(edges):
    """Solve r(u) >= w + r(v) by longest paths, allowing length zero."""
    rank = {s: 0 for edge in edges for s in edge}
    for _ in range(len(rank)):
        changed = False
        for (u, v), w in edges.items():
            if rank[u] < w + rank[v]:
                rank[u] = w + rank[v]
                changed = True
        if not changed:
            return rank
    raise ValueError("Positive cycle in width constraints")


def make(code, depth):
    table = dec(code, 3)

    def advance(stack, bit):
        # Each scan discards its first bit, starting the next scan one
        # wire later. Only the first 'depth' states are retained.
        after = []
        for state in (stack + (0,))[:depth]:
            state, bit = table[state, bit]
            after.append(state)
        return tuple(after)

    states = {(): 0}
    rows = []
    todo = deque(states)
    while todo:
        stack = todo.popleft()
        row = []
        for bit in (0, 1):
            dest = advance(stack, bit)
            if dest not in states:
                states[dest] = len(states)
                todo.append(dest)
            row.append(states[dest])
        rows.append(row)

    # A node has the current scan state and two stacks reading the input
    # and retained output. Stopping here flushes zero, one or two bits.
    nodes = {(table[0, b][0], advance((), b), ()) for b in (0, 1)}
    todo = deque(sorted(nodes))
    edges = {}
    while todo:
        q, u, v = todo.popleft()
        r, a = table[q, 0]
        flush = a + 2 * table[r, 0][1]
        size = flush.bit_length()
        dest = v
        for i in range(size):
            dest = advance(dest, (flush >> i) & 1)
        edges[u, dest] = max(edges.get((u, dest), -1), size - 1)
        for bit in (0, 1):
            r, out = table[q, bit]
            child = (r, advance(u, bit), advance(v, out))
            if child not in nodes:
                nodes.add(child)
                todo.append(child)

    # Identify states with identical charges on all possible continuations.
    rank = charges(edges)
    values = [rank.get(s, 0) for s in states]
    partition = values
    while True:
        groups = {}
        refined = [groups.setdefault((partition[i], partition[j], cost), len(groups))
                   for (i, j), cost in zip(rows, values)]
        if partition == refined:
            triples = {(q, refined[states[u]], refined[states[v]]) for q, u, v in nodes}
            return list(groups), sorted(triples)
        partition = refined


def fmt(rows):
    def group(block):
        return ', '.join('(' + ','.join(map(str, r)) + ')' for r in block)
    return '[\n    ' + ',\n    '.join(group(rows[j:j+5]) for j in range(0, len(rows), 5)) + ']'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    cases = []
    for code, depth in DEPTH.items():
        rows, nodes = make(code, depth)
        if args.lean:
            cases.append(f'  ({code}, {fmt(rows)}, {fmt(nodes)})')
        else:
            print(code, 'depth', depth, 'states', len(rows), 'nodes', len(nodes),
                  'max correction', max(row[2] for row in rows))
    if args.lean:
        print("""import SmallMachineCredit

namespace SmallMachineCredit
open SmallMachineBound SmallMachineRegular

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def witnesses : List (Nat × Automaton × List Node) := [""")
        print(',\n'.join(cases) + ']')
        print("""
theorem checked : ∀ w ∈ witnesses, Good w.1 w.2.1 w.2.2 := by decide +kernel

theorem every_code {c : Nat} (mem : c ∈ witnesses.map Prod.fst) : Cycles c := by
  obtain ⟨⟨d,a,v⟩,hm,eq⟩ := List.mem_map.mp mem
  change d = c at eq
  subst d
  exact (checked _ hm).cycles

end SmallMachineCredit""")


if __name__ == "__main__":
    main()
