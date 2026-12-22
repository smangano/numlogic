"""M12 fixed searches. The only task input is a six-row scanner.

See FIXED.md for the frozen M10 schedule, finite induction rules and costs.
"""

from itertools import product
import json
import math
import subprocess
import sys

from . import driver, products, weighted_kernel
from ._worker import command
from .record import ROOT, cpu
from .scanner import orbit, table


def schedule():
    """Two width comparisons, three depths, then the 540 M10 price vectors."""
    for gap in (3, 4):
        yield "width", {"delay": 3, "gap": gap, "floor": 6}
    for depth in (1, 3, 5):
        yield "corrected", {"depth": depth}
    for delay, gap, history in product(range(3), (1, 2), (1, 2)):
        for weights in product((1, 2, 3), repeat=2**history):
            yield "weighted", dict(delay=delay, gap=gap, weights=list(weights),
                                   first=[], last=[], extra=0)


def _width(rows, delay, gap, floor):
    """Compare lengths of F^delay and F^(delay+gap) with aligned wires."""
    depth = delay + gap

    def advance(state, bit, padding):
        _, count, queue, longer, *layers = state
        wires = [bit]
        for i, q in enumerate(layers):
            layers[i], out = products._wire(rows, q, wires[-1])
            wires.append(out)
        # Bit i of the last stream arrives gap clocks after bit i of the
        # earlier stream. A high 1 in the earlier stream cancels any lower
        # excess, even if both streams have a 1 here.
        if wires[-1] is not None:
            if queue >> (gap - 1):
                longer = 0
            elif wires[-1] and count == floor:
                longer = 1
            count = min(count + 1, floor)
        if wires[delay] is not None:
            queue = (queue * 2 + wires[delay]) % (1 << gap)
        return bit, count, queue, longer, *layers

    return products._Product((1, 0, 0, 0) + (-1,) * depth, advance, lambda s: s[3] == 0,
                             2 * depth, products._scanner(rows) + [delay, gap, 3, floor])


def _corrected(rows, depth):
    """Adapt the generic part of claude/machines/width_credit.py, without minimization."""
    # States remember a stack of scans, each starting one clock later.
    stacks = [()]
    ids = {(): 0}
    automaton = []
    for stack in stacks:
        edges = []
        for bit in (0, 1):
            child = []
            for q in (stack + (0,))[:depth]:
                q, bit = rows[2*q + bit]
                child.append(q)
            key = tuple(child)
            if key not in ids:
                ids[key] = len(stacks)
                stacks.append(key)
            edges.append(ids[key])
        automaton.append(edges + [0])

    # A reachable node carries scanner state, input and output automaton
    # states. The initial emission is discarded. Stopping appends the
    # shortest flush and contributes one lower bound on the correction.
    nodes = sorted({(rows[b][0], automaton[0][b], 0) for b in (0, 1)})
    seen = set(nodes)
    constraints = set()
    for q, u, v in nodes:
        mid, low = rows[2*q]
        flush = low + 2 * rows[2*mid][1]
        end = v
        for i in range(flush.bit_length()):
            end = automaton[end][(flush >> i) & 1]
        constraints.add((u, end, flush.bit_length() - 1))
        for bit in (0, 1):
            dest, out = rows[2*q + bit]
            child = dest, automaton[u][bit], automaton[v][out]
            if child not in seen:
                nodes.append(child)
                seen.add(child)

    # Longest paths from zero initial charges. A positive cycle precludes
    # this correction at this depth. It says nothing about another rank.
    for _ in automaton:
        changed = False
        for u, v, cost in constraints:
            if automaton[u][2] < automaton[v][2] + cost:
                automaton[u][2] = automaton[v][2] + cost
                changed = True
        if not changed:
            return {"binding": products._scanner(rows) + [depth],
                    "automaton": automaton, "nodes": list(map(list, nodes))}
    return None


def _check_corrected(rows, depth, proof):
    """Check the finite premises of lean/SmallMachineCredit.lean, Good.cycles."""
    if type(proof) is not dict or set(proof) != {"binding", "automaton", "nodes"}:
        raise ValueError("invalid corrected-width certificate")
    binding = proof["binding"]
    if (type(binding) is not list or any(type(n) is not int for n in binding)
            or binding != products._scanner(rows) + [depth]):
        raise ValueError("wrong corrected-width binding")
    automaton, nodes = proof["automaton"], proof["nodes"]
    if type(automaton) is not list or not 1 <= len(automaton) <= sum(3**i for i in range(depth+1)):
        raise ValueError("invalid correction table size")
    n = len(automaton)
    if type(nodes) is not list or not 1 <= len(nodes) <= 3*n*n:
        raise ValueError("invalid correction product size")
    for triples, limits in ((automaton, (n, n, n)), (nodes, (3, n, n))):
        for row in triples:
            if (type(row) is not list or len(row) != 3
                    or any(type(x) is not int or not 0 <= x < m for x, m in zip(row, limits))):
                raise ValueError("invalid correction triple")

    # Each relation member is an induction hypothesis. Check all of them.
    relation = set(map(tuple, nodes))
    if len(relation) != len(nodes) or any(
            (rows[b][0], automaton[0][b], 0) not in relation for b in (0, 1)):
        raise ValueError("invalid initial relation")
    for q, u, v in relation:
        for b in (0, 1):
            dest, out = rows[2*q + b]
            if (dest, automaton[u][b], automaton[v][out]) not in relation:
                raise ValueError("missing correction successor")
        mid, first = rows[2*q]
        _, second = rows[2*mid]
        suffix = (first, second) if second else (1,) if first else ()
        for b in suffix:
            v = automaton[v][b]
        if len(suffix) + automaton[v][2] > 1 + automaton[u][2]:
            raise ValueError("correction fails at flush")


def _candidate(rows, args):
    return dict(format=driver.CLAIM, method="weighted", args=args, rows=list(map(list, rows)))


def _produce(rows, kind, args):
    if kind == "width":
        try:
            return "proof", products._generate(_width(rows, **args))
        except products.Counterexample as exc:
            return "refuted", {"seed": exc.x}
        except ValueError as exc:
            if str(exc) != "product state limit exceeded":
                raise
            return "unsupported", str(exc)
    if kind == "corrected":
        proof = _corrected(rows, **args)
        if proof is None:
            return "unsupported", "positive cycle in correction constraints"
        return "proof", proof
    packet = driver.produce(_candidate(rows, args))
    return ("refuted" if packet["kind"] == "witness" else packet["kind"]), packet


def _check_miss(rows, attempt, outcome):
    kind, args, evidence = attempt["kind"], attempt["args"], attempt["evidence"]
    if kind == "width" and outcome == "refuted":
        path = orbit(rows, evidence["seed"], args["delay"] + args["gap"])
        if path[-1].bit_length() <= max(path[args["delay"]].bit_length(), args["floor"]):
            raise RuntimeError("width failure disagrees with direct orbit")
    if kind == "weighted":
        result = driver.check(_candidate(rows, args), evidence)
        if outcome not in ("refuted", "unsupported") or result["verdict"] != outcome:
            raise RuntimeError(f"invalid weighted evidence: {result}")


def replay(rows, attempt):
    """Recheck a positive table, ignoring any recorded verdict. Return its checker."""
    rows = table(list(map(list, rows)))
    kind, args, proof = attempt["kind"], attempt["args"], attempt["evidence"]
    if (kind, args) not in schedule():
        raise ValueError("unknown fixed proposal")
    if kind == "width":
        if any(type(x) is not int for x in args.values()):
            raise ValueError("invalid width parameters")
        products._check(_width(rows, **args), proof)
    elif kind == "corrected":
        if type(args["depth"]) is not int:
            raise ValueError("invalid corrected-width parameters")
        _check_corrected(rows, args["depth"], proof)
    else:
        result = driver.check(_candidate(rows, args), proof)
        if result["verdict"] != "verified" or result["checker"] != "lean":
            raise ValueError("weighted evidence rejected")
        return "lean"
    return "finite"


def _fresh(rows, attempt):
    data = [rows, {key: attempt[key] for key in ("kind", "args", "evidence")}]
    check = subprocess.run(command("fixed"), cwd=ROOT, pass_fds=weighted_kernel.pass_fds(),
                           input=json.dumps(data), capture_output=True, text=True, timeout=360)
    if check.returncode or check.stdout.strip() not in ("finite", "lean"):
        raise RuntimeError(f"fixed evidence failed replay: {check.stderr[:1000]}")
    return check.stdout.strip()


def search(rows, budget):
    """One task with a single CPU limit. Charge all helpers, including Lean."""
    start = cpu()
    if type(budget) not in (int, float) or not math.isfinite(budget) or budget < 0:
        raise ValueError("expected a finite nonnegative CPU allowance")
    rows = table(list(map(list, rows)))
    deadline = start + budget
    attempts = []
    choices = schedule()
    verdict = "exhausted"
    while cpu() < deadline:
        begin = cpu()
        proposal = next(choices, None)
        if proposal is None:
            break
        kind, args = proposal
        generated = cpu()
        attempt = dict(kind=kind, args=args, generation_ms=1000*(generated-begin), sample_ms=0,
                       library_ms=0, production_ms=0, checking_ms=0, checker="none", verdict="timeout")
        attempts.append(attempt)
        if generated >= deadline:
            break
        outcome, attempt["evidence"] = _produce(rows, kind, args)
        produced = cpu()
        attempt["production_ms"] = 1000*(produced-generated)
        if produced >= deadline:
            break
        if outcome == "proof":
            attempt["checker"] = _fresh(rows, attempt)
        else:
            _check_miss(rows, attempt, outcome)
        end = cpu()
        attempt["checking_ms"] = 1000*(end-produced)
        if end >= deadline:
            break
        if outcome == "proof":
            verdict = attempt["verdict"] = "verified"
            break
        attempt["verdict"] = outcome
    elapsed = cpu() - start
    if elapsed >= budget:
        verdict = "timeout"
        if attempts and attempts[-1]["verdict"] == "verified":
            attempts[-1]["verdict"] = "timeout"
    return dict(verdict=verdict, attempts=attempts, cpu_ms=elapsed*1000,
                overrun_ms=1000*max(0, elapsed-budget))


if __name__ == "__main__":
    # Private child entry point receives only the validated scanner and data.
    print(replay(*json.load(sys.stdin)))
