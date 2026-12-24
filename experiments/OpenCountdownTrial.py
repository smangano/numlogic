"""Time-limited LIndA trials. See notes/open-countdown-trial.md.

Use a separate process per scanner so the deadline includes SAT, construction
and validation. No limit on states, prefixes, suffixes, rounds or input widths.
"""
import argparse
from dataclasses import asdict
from itertools import count
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

from CountdownTeacher import ALPHABET, Reader
from OpenCountdownTeacher import FailedGoal, GOALS, PeriodTeacher


def ordered(words):
    return sorted(words, key=lambda w: (len(w), w))


class Table:
    """Figure 2 of Stan et al. Increment suffixes, rebuild on prefix changes."""

    def __init__(self, solver, teacher, prefixes):
        self.sat = solver
        self.teacher = teacher
        self.fresh = count(2).__next__
        self.sat.add_clause([1])  # ±1 are the two constants
        self.p = ordered(prefixes)
        self.ext = [u + a for u in self.p for a in ALPHABET]
        self.basis = {u: self.fresh() for u in self.p}
        self.guards = {}
        self.edges = {}
        self.labels = {}
        self.links = {}
        self.hints = set()
        self.suffixes = set()
        self.sat.add_clause([self.basis[""]])

    def exclusive(self, choices):
        # Sequential at-most-one, linear rather than pairwise.
        prev = None
        for i, v in enumerate(choices):
            if prev is not None:
                self.sat.add_clause([-prev, -v])
            if i + 1 < len(choices):
                nxt = self.fresh()
                self.sat.add_clause([-v, nxt])
                if prev is not None:
                    self.sat.add_clause([-prev, nxt])
                prev = nxt

    def extend(self, suffixes):
        columns = ordered(suffixes - self.suffixes)
        fresh = not self.suffixes
        self.suffixes.update(columns)
        labels = self.labels
        add = self.sat.add_clause
        for u in ["", *self.ext]:
            for s in columns:
                w = u + s
                if w in labels:
                    continue
                label, target = self.teacher.query(w)
                labels[w] = self.fresh() if label is None else (1 if label else -1)
                if target is not None:
                    self.links[w] = target
        for w, v in self.links.items():
            if v in labels and w not in self.hints:
                add([-labels[w], labels[v]])
                self.hints.add(w)

        rows = {u: [labels[u + s] for s in columns] for u in ["", *self.ext]}
        for ua in self.ext:
            source = self.basis[ua[:-1]]
            if fresh:
                self.edges[ua] = {}
            choices = self.edges[ua]
            for v in self.p if fresh else list(choices):
                # Fold known labels before generating conditional equalities.
                different = [(x, y) for x, y in zip(rows[ua], rows[v]) if x != y]
                if any(x == -y for x, y in different):
                    if not fresh:
                        add([-choices.pop(v)])
                    continue
                if fresh:
                    e = choices[v] = self.fresh()
                    add([-e, source])
                    add([-e, self.basis[v]])
                e = choices[v]
                for x, y in different:
                    if x != -1 and y != 1:
                        add([-e, -x, y])
                    if y != -1 and x != 1:
                        add([-e, -y, x])
            if fresh:
                guard = self.fresh()
                self.guards[guard] = ua
                add([-guard, -source, *choices.values()])
                self.exclusive(list(choices.values()))
                if ua in self.basis:
                    add([-self.basis[ua], choices[ua]])

    def solve(self):
        if not self.sat.solve(assumptions=list(self.guards)):
            core = self.sat.get_core() or []
            extra = {self.guards[g] for g in core} - set(self.p)
            if not extra:
                raise RuntimeError("Inconsistent observations or missing closure assumption")
            return None, ordered(extra)
        model = set(self.sat.get_model())
        states = [u for u in self.p if self.basis[u] in model]
        index = {w: i for i, w in enumerate(states)}

        def dest(ua):
            v, = [v for v, e in self.edges[ua].items() if e in model]
            return index[v]

        return Reader([[dest(u+a) for a in ALPHABET] for u in states],
                      [i for i, u in enumerate(states) if self.labels[u] in model]), None


def learn(code, emit):
    from pysat import __version__
    from pysat.solvers import Cadical195

    emit("start", code=code, goal=GOALS[code], pysat=__version__, solver="Cadical195")
    teacher = PeriodTeacher(code)
    prefixes, suffixes = {""}, {""}
    while True:
        with Cadical195() as solver:
            tab = Table(solver, teacher, prefixes)
            while True:
                emit("build", prefixes=len(prefixes), suffixes=len(suffixes))
                tab.extend(suffixes)
                emit("solve", words=len(tab.labels), implications=len(tab.hints),
                     variables=solver.nof_vars(), clauses=solver.nof_clauses())
                reader, extra = tab.solve()
                if reader is None:
                    emit("core", add=extra)
                    prefixes.update(extra)
                    break
                emit("candidate", dfa=asdict(reader))
                example = teacher.validate(reader)
                if example is None:
                    emit("valid", dfa=asdict(reader))
                    return
                emit("correct", example=example)
                new = {w[i:] for w in example for i in range(len(w)+1)} - suffixes
                if not new:
                    raise RuntimeError("Repeated correction despite full suffixes")
                suffixes.update(new)


def worker(code):
    start = monotonic()

    def emit(event, **fields):
        print(json.dumps(dict(event=event, t=round(monotonic()-start, 4), **fields),
                         separators=(",", ":")), flush=True)

    try:
        learn(code, emit)
    except FailedGoal as exc:
        emit("miss", seed=exc.args[0])


def supervise(code, seconds, output):
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), str(code), "--worker"]
    with output.open("xb") as log:
        start = monotonic()
        with subprocess.Popen(cmd, stdout=log) as p:
            try:
                if p.wait(timeout=max(0, seconds - (monotonic() - start))):
                    raise RuntimeError(f"Worker failed. Inspect {output}")
                status = "finished"
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
                status = "timeout"
    # Only complete events count if a writer was interrupted.
    with output.open("rb+") as log:
        data = log.read()
        log.seek(data.rfind(b"\n") + 1)
        log.truncate()
        result = dict(event=status, budget=seconds, elapsed=round(monotonic()-start, 4))
        log.write((json.dumps(result) + "\n").encode())
    print(code, result, output)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("code", type=int, choices=GOALS)
    cli.add_argument("--seconds", type=int, default=1200)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.worker:
        worker(args.code)
    elif args.seconds <= 0 or not args.output:
        cli.error("Set --output and use a positive duration")
    else:
        supervise(args.code, args.seconds, args.output)
