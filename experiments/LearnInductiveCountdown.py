"""Learn countdown readers without reference certificates.

Stan, Pommellet and Jacquot (arXiv:2602.21073), Algorithm 1 and Figure 2,
all-suffix variant. Requires z3-solver. See notes/inductive-countdown.md.
"""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
from time import monotonic

import z3

from CountdownTeacher import ALPHABET, Reader, Teacher

DATA = Path(__file__).resolve().parents[1] / "results" / "inductive-countdown.json"


def ordered(words):
    return sorted(words, key=lambda w: (len(w), w))


def table(teacher, prefixes, suffixes, deadline):
    """Solve the incomplete table or return missing prefixes from a closure core."""
    p = ordered(prefixes)
    s = ordered(suffixes)
    extensions = [u + a for u in p for a in ALPHABET]
    # P is prefix-closed, so every nonempty member already occurs in PΣ.
    cells = ordered({u + v for u in ["", *extensions] for v in s})
    solver = z3.Solver()
    labels = {}
    pairs = []
    for w in cells:
        label, nxt = teacher.query(w)
        labels[w] = z3.Bool("x" + w) if label is None else z3.BoolVal(label)
        if nxt is not None:
            pairs.append((w, nxt))
    # Also keep implications with a known endpoint. This propagates an
    # initial positive or a terminal negative across a change of width.
    hints = [(w, v) for w, v in pairs if v in labels]
    for w, v in hints:
        solver.add(z3.Implies(labels[w], labels[v]))

    basis = {u: z3.Bool("b" + u) for u in p}
    edge = {(ua, v): z3.Bool("e" + ua + ":" + v) for ua in extensions for v in p}
    solver.add(basis[""])
    for u in p[1:]:
        solver.add(z3.Implies(basis[u], z3.And(basis[u[:-1]], edge[u, u])))

    guards = {}
    for ua in extensions:
        source = basis[ua[:-1]]
        choices = [edge[ua, v] for v in p]
        guard = z3.Bool("c" + ua)
        guards[guard] = ua
        solver.add(z3.Implies(z3.And(guard, source), z3.Or(choices)),
                   z3.AtMost(*choices, 1))
        for v in p:
            # An active edge must lead to a selected representative with
            # identical observations in every column, including epsilon.
            same = [labels[ua+t] == labels[v+t] for t in s] if ua != v else []
            solver.add(z3.Implies(edge[ua, v], z3.And(source, basis[v], *same)))

    remaining = int(1000 * (deadline - monotonic()))
    if remaining <= 0:
        raise TimeoutError("Inconclusive during table construction")
    solver.set(timeout=remaining)
    status = solver.check(*guards)
    unknown = {w for w in cells if teacher.query(w)[0] is None}
    stats = dict(prefixes=len(p), suffixes=len(s), cells=len(cells),
                 unknown=len(unknown),
                 implications=len(hints),
                 unknown_pairs=sum(w in unknown and v in unknown for w, v in hints))
    if status == z3.unknown:
        raise TimeoutError("Inconclusive: " + solver.reason_unknown())
    if status == z3.unsat:
        added = ordered({guards[g] for g in solver.unsat_core()} - prefixes)
        if not added:
            raise ValueError("Unsatisfiable without a new closure prefix")
        stats["add_prefixes"] = added
        return None, stats

    model = solver.model()

    def on(b):
        return z3.is_true(model.eval(b, model_completion=True))

    states = [u for u in p if on(basis[u])]
    rows = [[next(j for j, v in enumerate(states) if on(edge[u+a, v]))
             for a in ALPHABET] for u in states]
    reader = Reader(rows, [i for i, u in enumerate(states) if on(labels[u])])
    stats["states"] = len(states)
    return reader, stats


def learn(code, seconds=60):
    teacher = Teacher(code)
    deadline = monotonic() + seconds
    prefixes, suffixes = {""}, {""}
    trace = []
    while monotonic() < deadline:
        reader, event = table(teacher, prefixes, suffixes, deadline)
        trace.append(event)
        if reader is None:
            prefixes.update(event["add_prefixes"])
            continue
        example = teacher.validate(reader)
        if example is None:
            if monotonic() >= deadline:
                break
            return dict(code=code, solver=z3.get_version_string(), dfa=asdict(reader), trace=trace)
        event["rejected"] = asdict(reader)
        event["counterexample"] = list(example)
        # A pair contributes both words. Their membership implication enters
        # the next table automatically, since the empty prefix is present.
        new = {w[i:] for w in example for i in range(len(w)+1)} - suffixes
        if not new:
            raise ValueError("Repeated counterexample despite full suffixes")
        suffixes.update(new)
    raise TimeoutError(f"{code}: inconclusive after {seconds} seconds")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="record the full learning trace")
    mode.add_argument("--replay", action="store_true", help="require the stored trace exactly")
    args = parser.parse_args()
    results = []
    for code in (14252, 9450):
        result = learn(code)
        results.append(result)
        events = result["trace"]
        print(code, "rounds", len(events), "cores", sum("add_prefixes" in e for e in events),
              "pair counterexamples", sum(len(e.get("counterexample", [])) == 2 for e in events),
              "states", len(result["dfa"]["rows"]))
    if args.write:
        DATA.write_text(json.dumps(results, indent=2) + "\n")
    elif args.replay and json.loads(DATA.read_text()) != results:
        raise SystemExit("Trace changed. Check solver version and verify the learned languages.")


if __name__ == "__main__":
    main()
