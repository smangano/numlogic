"""Concrete rejection evidence for D2.4. Only Lean can certify a survivor."""
from itertools import product
import re
import subprocess

from . import d24lang as lang


def counterexample(task):
    """Return a real input word or None. Use no auxiliary observations."""
    for n in range(7):
        for bits in product((0, 1), repeat=n):
            word = list(bits)
            _, l, r, _ = lang.trace(task, word)[-1]
            if l > r:
                return word
    return None


def valid_failure(task, candidate, step):
    if type(step) is not dict or set(step) != {"before", "bit", "after"}:
        return False
    p, b, q = step["before"], step["bit"], step["after"]
    if (any(type(w) is not list or len(w) != 4 or any(type(i) is not int for i in w)
            for w in (p, q)) or p[0] not in (0, 1) or type(b) is not int or b not in (0, 1)):
        return False
    return (lang.holds(candidate["clauses"], p)
            and q == lang.advance(task, candidate["aux"], p, b)
            and not lang.holds(candidate["clauses"], q))


def _literal(x):
    return str(x) if x >= 0 else f"(- {-x})"


def _linear(coeffs, terms):
    return "(+ " + " ".join(f"(* {_literal(a)} {t})" for a, t in zip(coeffs, terms)) + ")"


def _invariant(clauses, state, l, r, h):
    tests = [f"(<= {l} {r})"]
    for guard, a, b, c, mod, d in clauses:
        if guard in (-1, state):
            value = _linear([a, b, c], [l, r, h])
            tests.append(f"(= (mod {value} {mod}) {d})" if mod
                         else f"(>= {value} {_literal(d)})")
    return "(and " + " ".join(tests) + ")"


def _query(task, candidate):
    lang.validate_task(task)
    lang.validate_candidate(candidate)
    return _preservation_query(task, candidate)


def _preservation_query(task, candidate):
    """Only for validated arithmetic or internally generated Houdini atoms."""
    head = "(set-logic QF_LIA)\n" + "".join(f"(declare-const {v} Int)\n" for v in "slrhb")
    cs = candidate["clauses"]
    m, z, o = candidate["aux"]
    cases = []
    for i, (q, f, g) in enumerate(task["rows"]):
        state, bit = divmod(i, 2)
        before = _invariant(cs, state, "l", "r", "h")
        after = _invariant(cs, q, _linear(f, ["l", "r", "1"]), _linear(g, ["l", "r", "1"]),
                           _linear([m, o if bit else z], ["h", "1"]))
        cases.append(f"(and (= s {state}) (= b {bit}) {before} (not {after}))")
    return head + "(assert (or " + " ".join(cases) + "))\n(check-sat)\n"


def _z3(text):
    try:
        p = subprocess.run(["z3", "-in", "-smt2"], input=text, text=True,
                           capture_output=True, timeout=10)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise RuntimeError("fresh search requires a working z3 executable on PATH") from exc
    if p.returncode or p.stdout.splitlines()[:1] not in (["sat"], ["unsat"]):
        raise RuntimeError("no definitive Z3 answer: " + (p.stdout + p.stderr)[:250])
    return p.stdout.strip()


def solver_step(task, candidate):
    """Find a preservation failure over all integers. Replay each model locally."""
    return _solve(task, candidate, _query(task, candidate))


def _solve(task, candidate, query):
    if _z3(query) == "unsat":
        return None
    output = _z3(query + "(get-value (s l r h b))\n")
    items = re.findall(r"\(([slrhb])\s+(\d+|\(-\s+\d+\))\)", output)
    if sorted(k for k, _ in items) != sorted("slrhb"):
        raise ValueError("incomplete Z3 assignment")
    model = {k: int("".join(x.strip("()").split())) for k, x in items}
    before = [model[k] for k in "slrh"]
    bit = model["b"]
    if before[0] not in (0, 1) or bit not in (0, 1):
        raise ValueError("invalid finite component")
    step = dict(before=before, bit=bit, after=lang.advance(task, candidate["aux"], before, bit))
    if not valid_failure(task, candidate, step):
        raise ValueError("solver model fails the actual transition check")
    return step


def assess(task, candidate, oracle=solver_step):
    """Score against a fixed grid. Recompute all successors with this candidate's H."""
    lang.validate_task(task)
    lang.validate_candidate(candidate)
    cs, aux = candidate["clauses"], candidate["aux"]
    if not lang.holds(cs, task["start"] + [0]):
        return dict(stage="initial", status="initial", step=None, score=1)
    first, admitted, failures = None, 0, 0
    for s, l, r, h in product(range(2), range(-2, 4), range(-2, 4), range(-1, 2)):
        p = [s, l, r, h]
        if not lang.holds(cs, p):
            continue
        admitted += 2
        for bit in (0, 1):
            q = lang.advance(task, aux, p, bit)
            if not lang.holds(cs, q):
                failures += 1
                if first is None:
                    first = dict(before=p, bit=bit, after=q)
    if first is not None:
        # Fraction of admitted edges preserved. A high score earns no proof.
        score = 2 + 1000 * (admitted-failures) // admitted
        return dict(stage="grid", status="step", step=first, score=score)
    step = oracle(task, candidate)
    if step is not None:
        if not valid_failure(task, candidate, step):
            raise ValueError("invalid recorded failed step")
        return dict(stage="solver", status="step", step=step, score=1002)
    # Provisional until the driver has replayed every distinct winner in Lean.
    return dict(stage="solver", status="proved", step=None, score=1003)
