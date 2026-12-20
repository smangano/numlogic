"""Exact linear tests for the remaining four-bit scores of 17169.

Run with Python 3 and Z3 on PATH. The graph reads the earlier value
y = F^j(x), low bit first. Its accepting paths have weight P(F^k(y))-P(y).
Independent of Z3, the proofs and certificates replay via audit_17169.py.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from cost import feed, nonzero, scan
from show import dec
from audit_17169 import high, low, price


def image_start(table, j):
    # Each newly initialized tick drops its first output.
    states = {()}
    for _ in range(j):
        states = {feed(table, s+(0,), b)[0] for s in states for b in (0, 1)}
    return frozenset(states)


def image_step(table, states, bit):
    return frozenset(t for s in states for b in (0, 1)
                     for t, out in [feed(table, s, b)] if out == bit)


def advance(h, history, bit, last):
    """Charge completed windows and endpoints in canonical integer order."""
    if history is None:
        if bit or last:
            return None
        return None, ()
    length, bits = history
    high = bits + (bit << min(length, h-1))
    if length+1 < h:
        if last:
            return None, (f"s{high}",)
        return (length+1, high), ()
    terms = (f"w{high}",)
    if length < h:
        terms += (f"l{high}",)
    if last:
        return None, terms + (f"r{high}",)
    return (h, high >> 1), terms


def finish(table, h, stack, history):
    """Charge the remaining significant bits of the true zero-tail output."""
    tail = scan(table, stack, 0)
    if not tail:
        return () if history is None else None
    if history is None:
        return None
    terms = ()
    while tail:
        tail, bit = divmod(tail, 2)
        history, fees = advance(h, history, bit, tail == 0)
        terms += fees
    return terms


def graph(code, j, k, h):
    if not (0 <= j <= 3 and 1 <= k <= 4 and 1 <= h <= 4):
        raise ValueError("Outside the audited grid")
    table = dec(code, 3)
    bad = nonzero(table, j)
    initial = image_start(table, j)
    # Vertices 0 and 1 are the source and sink.
    states, ids, edges = [], {}, []

    def vertex(state):
        if state not in ids:
            ids[state] = len(states)+2
            states.append(state)
        return ids[state]

    # One track guesses a zero output. The other guesses a positive
    # output, and must eventually choose its final one.
    for history, fees in [((0, 0), ()), (None, ("s0",))]:
        dst = vertex((initial, (), 0, (0, 0), history))
        edges.append((0, dst, fees, ()))
    for state in states:
        src = ids[state]
        image, stack, length, before, after = state
        for b in (0, 1):
            targets = image_step(table, image, b)
            if not targets:
                continue
            if len(stack) < k:
                st, _ = feed(table, stack+(0,), b)
                choices = [(after, ())]
            else:
                st, out = feed(table, stack, b)
                choices = [advance(h, after, out, False)]
                if out:
                    choices.append(advance(h, after, out, True))
            new_before, paid = advance(h, before, b, False)
            for choice in choices:
                if choice is None:
                    continue
                new_after, debit = choice
                dst = vertex((targets, st, min(6, length+1), new_before, new_after))
                edges.append((src, dst, debit, paid))
                if b and length == 6 and targets - bad:
                    tail = finish(table, h, st, new_after)
                    if tail is not None:
                        _, end_paid = advance(h, before, b, True)
                        edges.append((src, 1, debit + tail, end_paid))

    # Discard states that cannot reach a legitimate pair of endings.
    back = defaultdict(set)
    for src, dst, _, _ in edges:
        back[dst].add(src)
    todo, live = [1], {1}
    for dst in todo:
        for src in back[dst] - live:
            live.add(src)
            todo.append(src)
    if 0 not in live:
        raise ValueError("No reachable comparison above the threshold")
    return live, [edge for edge in edges if edge[1] in live]


def solve(code, j, k, h, expected):
    live, edges = graph(code, j, k, h)
    variables = [f"{letter}{n}" for letter in "wlrs" for n in range(1 << h)]
    lines = ["(set-logic QF_LRA)"]
    for name in variables + [f"p{v}" for v in sorted(live)]:
        lines.append(f"(declare-const {name} Real)")
    for n in range(1 << h):
        lines.append(f"(assert (>= w{n} 1))")
    lines += ["(assert (= p0 0))", "(assert (<= p1 0))"]
    for src, dst, debit, paid in edges:
        lhs = " ".join([f"p{src}", *debit])
        rhs = " ".join([f"p{dst}", *paid])
        lines.append(f"(assert (<= (+ {lhs}) (+ {rhs})))")
    lines.append("(check-sat)")
    # Also ask whether the SAME explicit prices work in every positive
    # 17169 case. Short scores match the scan including its sentinel.
    answers = [expected]
    if code == 17169 and expected == "sat":
        for i in range(16):
            lines += [f"(assert (= w{i} {price(i)}))", f"(assert (= l{i} {10+low(i)}))",
                      f"(assert (= r{i} {high(i)}))"]
        for i, amount in enumerate([0, 2, 4, 4, 8, 10, 6, 12]):
            lines.append(f"(assert (= s{i} {amount}))")
        lines.append("(check-sat)")
        answers.append("sat")
    result = subprocess.run(["z3", "-in"], text=True, input="\n".join(lines),
                            capture_output=True, timeout=90)
    if result.returncode or result.stdout.split() != answers:
        raise RuntimeError(f"{code, j, k, h}: {result.stdout} {result.stderr}")
    print(code, j, k, h, len(live), len(edges), *answers, flush=True)


if __name__ == "__main__":
    print("code j k h vertices edges free-prices [fixed-prices]")
    solve(1710, 0, 2, 2, "sat")
    solve(23643, 3, 3, 4, "unsat")
    for delay, gap in product((3, 2), range(1, 5)):
        solve(17169, delay, gap, 4, "sat" if gap % 2 == 0 else "unsat")
