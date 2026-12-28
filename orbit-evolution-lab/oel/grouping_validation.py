"""Fixed arithmetic controls only. No problem file, search population or holdout."""

import argparse
import json
from dataclasses import dataclass
from time import process_time

from .grouping_graph import Score, score, verify
from .grouping_policy import beam
from .grouping_product import Product, certify, product, scanner
from .grouping_reader import Moore, normalize
from .scanner import tick


FLAT = Moore(0, ((0, 0),), (0,))
HALVE = 7998
# Emit the delayed sum of x and one. State 0 carries, 1/2 delay a one/zero.
INCREMENT = sum(v * 6**i for i, v in enumerate((2, 0, 5, 3, 4, 2)))
# Keep the first, third, ... one of each low-first run, then drop one wire.
ALTERNATE = sum(v * 6**i for i, v in enumerate((0, 3, 0, 0, 0, 3)))
CONTROLS = {
    HALVE: Moore(0, ((1, 1), (1, 1)), (0, -1)),
    INCREMENT: Moore(0, ((1, 0), (1, 1)), (1, 0)),
    ALTERNATE: Moore(0, ((0, 1), (0, 2), (0, 1)), (0, -1, -2)),
}


def reference(code, x):
    if code == HALVE:
        return x // 2
    if code == INCREMENT:
        return x + 1
    if code == ALTERNATE:
        # Non-overlapping pairs in each run remove its even positions.
        return int(bin(x)[2:][::-1].replace("11", "10")[::-1], 2) // 2
    raise ValueError("unknown control")


@dataclass(frozen=True)
class Result:
    graph: Product
    proof: Score
    pairs: tuple
    cuts: tuple

    def rank(self):
        joint = self.graph.joint
        # Use each control's own alphabet, including the stationary symbol.
        alphabet = set(joint.moves)
        paths = [set(range(len(joint.moves)))]
        count = 0
        for _ in range(8):
            children = []
            for vertices in paths:
                for move in alphabet:
                    targets = {j for i, j in self.graph.edges
                               if i in vertices and joint.moves[i] == move}
                    if targets:
                        children.append(targets)
            paths = children
            count += len(paths)
        labels = tuple(-1 if v is None else v for v in joint.label)
        return (self.proof.rate, self.proof.allowance, count, joint.states,
                len(self.cuts), joint.step, labels, joint.moves)

    def edits(self):
        cycle = self.proof.cycle
        priority = tuple(zip(cycle, cycle[1:] + cycle[:1]))
        yield from priority
        yield from (edge for edge in self.graph.edges if edge not in priority)


def evaluate(code, grouping=FLAT):
    joint = normalize(CONTROLS[code], grouping)
    graph = product(code, joint)
    pairs, cuts = certify(code, joint, graph.witnesses)
    result = score(joint.moves, graph.edges)
    verify(joint.moves, graph.edges, result)
    return Result(graph, result, pairs, cuts)


def control_run(code):
    def split(parent, edge):
        if sum(i == edge[0] for i, j in parent.graph.edges) < 2:
            return None
        return evaluate(code, parent.graph.split(edge))

    start = process_time()
    initial = evaluate(code)
    remaining = 10 - (process_time() - start)
    if remaining <= 0:
        raise TimeoutError("control setup timed out")
    run = beam(initial, Result.edits, split, key=Result.rank,
               states=lambda r: r.graph.joint.states,
               identity=lambda r: r.graph.joint, max_attempts=16, cpu_seconds=remaining)
    if run.stop == "cpu":
        raise TimeoutError("incomplete control")
    winner = min(run.archive, key=Result.rank)
    if process_time() - start >= 10:
        raise TimeoutError("control ranking timed out")
    return run, winner


def validate():
    for code in CONTROLS:
        run, winner = control_run(code)
        # Independent bounded diagnostic. Kernel replay covers every width.
        rows = scanner(code)
        observed = set()
        joint = winner.graph.joint
        for x in range(4096):
            y = reference(code, x)
            i, j = joint.vertex(x), joint.vertex(y)
            if tick(rows, x) != y or joint.moves[i] != y.bit_length() - x.bit_length():
                raise ValueError(f"concrete mismatch at {code}, {x}")
            observed.add((i, j))
        if observed != set(winner.graph.edges):
            raise ValueError("bounded control edge set differs")
        yield code, run, winner


def report(code, run, result):
    g = result.graph
    fixed = run.archive[0].graph.joint.states
    return dict(code=code, attempts=run.attempts, stop=run.stop, distinct=len(run.archive),
                fixed=fixed, total=g.joint.states, additional=g.joint.states-fixed,
                vertices=len(g.joint.moves), edges=len(g.edges), forward=len(g.step),
                cuts=len(result.cuts), initial_rate=str(run.archive[0].proof.rate),
                rate=str(result.proof.rate), allowance=str(result.proof.allowance))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="emit Lean replay for all three controls")
    args = parser.parse_args()
    results = list(validate())
    if args.lean:
        from .grouping_replay import emit
        print(emit(results))
    else:
        print(json.dumps([report(*case) for case in results], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
