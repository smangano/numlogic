"""D2.4 integer register machines and conjunctions of guarded linear tests."""
from . import d2proof

MAX_CLAUSES = 3
ZERO = [0, 0, 0]
BARE = {"aux": ZERO, "clauses": []}


def _ints(values, size, limit):
    return (type(values) is list and len(values) == size and
            all(type(v) is int and abs(v) <= limit for v in values))


def validate_task(task):
    if (type(task) is not dict or set(task) != {"name", "start", "rows"}
            or type(task["name"]) is not str or not 1 <= len(task["name"]) <= 64
            or not task["name"].isascii() or not task["name"].isprintable()
            or not _ints(task["start"], 3, 64) or task["start"][0] not in (0, 1)
            or type(task["rows"]) is not list or len(task["rows"]) != 4):
        raise ValueError("expected a named two-state affine word machine")
    for row in task["rows"]:
        if (type(row) is not list or len(row) != 3 or type(row[0]) is not int
                or row[0] not in (0, 1) or not all(_ints(w, 3, 8) for w in row[1:])):
            raise ValueError("expected a next state and two affine rows")


def validate_word(word):
    if type(word) is not list or len(word) > 16 or not _ints(word, len(word), 1) or -1 in word:
        raise ValueError("expected zero to sixteen integer bits")


def validate_candidate(candidate):
    if (type(candidate) is not dict or set(candidate) != {"aux", "clauses"}
            or not _ints(candidate["aux"], 3, 3) or type(candidate["clauses"]) is not list
            or len(candidate["clauses"]) > MAX_CLAUSES):
        raise ValueError("expected one auxiliary fold and up to three clauses")
    for clause in candidate["clauses"]:
        if not _ints(clause, 6, 8):
            raise ValueError("expected six small integers in each clause")
        guard, a, b, c, modulus, d = clause
        if (guard not in (-1, 0, 1) or not (a or b or c)
                or max(abs(a), abs(b), abs(c)) > 4
                or not (modulus == 0 or 2 <= modulus <= 6 and 0 <= d < modulus)):
            raise ValueError("invalid guard, coefficients, modulus or residue")


def from_claim(name, claim):
    """Embed an existing D2.2 weak word goal. No hypothesis or proof is read."""
    d2proof.validate_claim(claim)
    if "law" not in claim:
        raise ValueError("expected a fold comparison")
    op, (l, f), (r, g) = d2proof.paired(claim["law"])
    if op != "le":
        raise ValueError("D2.4 targets weak inequalities")
    task = dict(name=name, start=[0, l, r], rows=[
        [0, [a, 0, b], [0, c, d]] for _state in (0, 1)
        for (a, b, _), (c, d, _) in zip(f, g)])
    validate_task(task)
    return task


def advance(task, aux, before, bit):
    _, l, r, h = before
    q, (a, b, c), (x, y, z) = task["rows"][2*before[0]+bit]
    return [q, a*l+b*r+c, x*l+y*r+z, aux[0]*h + aux[bit+1]]


def holds(clauses, state):
    s, l, r, h = state
    if l > r:
        return False
    for guard, a, b, c, m, d in clauses:
        if guard == -1 or guard == s:
            v = a*l+b*r+c*h
            if (v % m != d if m else v < d):
                return False
    return True


def trace(task, word, aux=ZERO):
    validate_word(word)
    states = [task["start"] + [0]]
    for bit in word:
        states.append(advance(task, aux, states[-1], bit))
    return states
