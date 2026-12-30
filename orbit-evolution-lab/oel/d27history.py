"""D2.7 synthetic regressions. The main experiment is the real 315 reader.

The old obstruction is finite. The two positive arguments (with history,
and after projecting it away) are replayable on every word in Lean.
"""
from itertools import product
from math import gcd

from . import d2journal, d2lean, d24lang as lang, d24lean, d24search, d25c, d26rules

FORMAT = "oel.d27.history.v1"
DEPTH = 3


def _fixtures():
    # Public tables and, separately, the visible coordinates of bad points.
    yield dict(name="H01", start=[0, 0, 0], rows=[
        [0, [1, 0, 0], [3, 3, 0]], [1, [1, 0, -2], [0, 1, 3]],
        [0, [1, 0, -1], [0, 1, 2]], [1, [1, 0, -2], [0, 1, 3]]]), [0, -12, 17]
    yield dict(name="H02", start=[0, 0, 0], rows=[
        [0, [1, 0, 0], [6, 5, 0]], [1, [1, 0, -1], [0, 1, 2]],
        [1, [1, 0, -2], [0, 1, 3]], [0, [1, 0, 0], [0, 1, 0]]]), [0, -27, 40]


def advance(task, aux, p, bit):
    """Select both increments at the old state. Neither register can read H."""
    i = 1 + 2*p[0]
    return lang.advance(task, [aux[0], aux[i], aux[i+1]], p, bit)


def _updates():
    # Non-bit-only increments, up to the simultaneous sign change H -> -H.
    choices = [c for c in product((-1, 0, 1), repeat=4)
               if c[:2] != c[2:] and next(x for x in c if x) > 0]
    for c in sorted(choices, key=lambda v: sum(map(abs, v))):
        yield [1, *c]


def _closed(task, aux, clauses):
    """Sufficient check for two global homogeneous inequalities plus R-L >= 0.

    Three independent normals define a cone with three generating rays.
    Test the offset at zero, then the linear part on each ray, separately.
    """
    normals = [a[1:4] for a in (d25c.GOAL, *clauses)]
    rays = []
    for i in range(3):
        x, y, z = normals[i-2]
        u, v, w = normals[i-1]
        ray = [y*w-z*v, z*u-x*w, x*v-y*u]
        det = sum(a*b for a, b in zip(ray, normals[i]))
        if not det:
            return False
        rays.append(ray if det > 0 else [-a for a in ray])
    if not lang.holds(clauses, task["start"]+[0]):
        return False
    for s, bit in product((0, 1), repeat=2):
        origin = advance(task, aux, [s, 0, 0, 0], bit)
        if not lang.holds(clauses, origin):
            return False
        for ray in rays:
            q = advance(task, aux, [s, *ray], bit)
            if not lang.holds(clauses, [a-b for a, b in zip(q, origin)]):
                return False
    return True


def solve(task):
    """Search on the table alone. Exhaustion is inconclusive."""
    lang.validate_task(task)
    pool = [a for a in d25c.atoms(True) if a[0] == -1 and a[3] and a[4:] == (0, 0)]
    for tried, aux in enumerate(_updates(), 1):
        points = [task["start"]+[0]]
        for i in range(31):  # All prefixes through length five.
            points.extend(advance(task, aux, points[i], b) for b in (0, 1))
        live = [a for a in pool if all(d25c._atom(a, p) for p in points)]
        for a, b in product(live, repeat=2):
            if a[3] > 0 > b[3] and _closed(task, aux, [a, b]):
                return dict(aux=aux, clauses=[list(a), list(b)]), tried
    return None


def _project(task, candidate):
    # Cancel H. Projection need not preserve inductiveness, so check it afresh.
    a, b = candidate["clauses"]
    x, y = (a[3]*b[i] - b[3]*a[i] for i in (1, 2))
    atom = [-1, x, y, 0, 0, 0]
    if not d26rules.sufficient(task, atom):
        raise ValueError("projected control failed")
    return atom


def _collision(task, aux):
    seen = {}
    queue = [dict(word=[], point=task["start"]+[0])]
    for row in queue:
        p, word = row["point"], row["word"]
        key = tuple(p[:3])
        if key in seen:
            if seen[key]["point"][3] != p[3]:
                return [seen[key], row]
            continue
        seen[key] = row
        if len(word) < 10:
            queue.extend(dict(word=word+[b], point=advance(task, aux, p, b)) for b in (0, 1))
    raise ValueError("expected distinct histories at one visible configuration")


def _backward(task):
    """Pull the gap through arbitrary rows, even allowing inconsistent state paths."""
    layer = {(-1, 1)}
    result = []
    for _ in range(DEPTH):
        pulled = set()
        for (a, b), (_, f, g) in product(layer, task["rows"]):
            x, y = (a*f[i]+b*g[i] for i in (0, 1))
            k = gcd(x, y)
            if k:
                pulled.add((x//k, y//k))
        layer = pulled
        result.append(sorted(map(list, layer)))
    return result


def _obstruction(task, visible, backward):
    """Every admissible atom accepts p, yet four zeros from p violate the goal."""
    s, l, r = visible
    if s != task["start"][0] or l > r:
        raise ValueError("expected a goal-satisfying point in the initial state")
    # Every admitted lower bound in a pulled direction (including guarded
    # ones active here) must hold at the start, which has the same guard.
    _, x, y = task["start"]
    if any(a*l+b*r < a*x+b*y for layer in backward for a, b in layer):
        raise ValueError("a backward direction could exclude this point")
    result = []
    word = [0]*(DEPTH+1)
    for aux in d24search.AUX:
        prefixes = [lang.trace(task, list(w), aux)[-1] for n in range(6)
                    for w in product((0, 1), repeat=n)]
        live = [a for a in d25c.atoms(True) if all(d25c._atom(a, p) for p in prefixes)]
        if d25c.GOAL not in live:
            raise ValueError("goal violated by a prefix")
        for h in sorted(range(-32, 33), key=abs):
            point = [*visible, h]
            if all(d25c._atom(a, point) for a in live):
                break
        else:
            raise ValueError("no obstruction in the old grammar at this point")
        q = point
        for bit in word:
            q = lang.advance(task, aux, q, bit)
        if q[1] <= q[2]:
            raise ValueError("continuation fails to break the goal")
        result.append(dict(aux=list(aux), point=point, word=word[:]))
    return result


def _history_proof(candidate):
    if type(candidate) is not dict or set(candidate) != {"aux", "clauses"}:
        raise ValueError("expected a helper and two clauses")
    aux, cs = candidate["aux"], candidate["clauses"]
    if not lang._ints(aux, 5, 1):
        raise ValueError("expected five small integer coefficients")
    lang.validate_candidate(dict(aux=lang.ZERO, clauses=cs))
    if len(cs) != 2:
        raise ValueError("expected two clauses")
    rows = "\n".join(f"  | {d24lean._bit(i//2)}, {d24lean._bit(i%2)} => ({aux[0]})*h + ({k})"
                     for i, k in enumerate(aux[1:]))
    return f"""
def price (s : Bool) (h : Int) (b : Bool) : Int :=
  match s, b with
{rows}

def holds : Registers → Int → Prop
  | (_s, u, v), _h => u ≤ v ∧
    {d24lean._clause(cs[0])} ∧ {d24lean._clause(cs[1])}

theorem initial : holds start 0 := by
  simp only [start, holds]
  decide +kernel

theorem preserved (p : Registers) (h : Int) (b : Bool) :
    holds p h → holds (tick p b) (price p.1 h b) := by
  rcases p with ⟨s, u, v⟩
  cases s <;> cases b <;> simp [holds, tick, price] <;> omega

theorem invariant (p : Registers) (h : Int) (x : Bits) (hp : holds p h) :
    ∃ k, holds (x.foldl tick p) k := by
  induction x generalizing p h with
  | nil => exact ⟨h, hp⟩
  | cons b xs ih => exact ih _ _ (preserved p h b hp)

theorem result (x : Bits) : {d24lean._GOAL} := by
  obtain ⟨_, hk⟩ := invariant start 0 x initial
  exact hk.1
"""


def replay_proofs(cases):
    jobs = [(r["task"], dict(candidate=dict(aux=lang.ZERO, clauses=[r["visible_control"]])))
            for r in cases]
    source, targets, _ = d24lean.render(jobs)
    for i, row in enumerate(cases):
        ns = f"D27History{i}"
        source += f"\nnamespace {ns}\n\n" + d24lean._machine(row["task"])
        source += _history_proof(row["reference"]) + f"\nend {ns}\n"
        targets.extend(ns+"."+t for t in ("initial", "preserved", "invariant", "result"))
    d2lean._check_generated(source, targets)
    return source


def build(replay=False):
    cases = []
    for task, visible in _fixtures():
        hit = solve(task)
        if hit is None:
            raise ValueError("bounded history search missed a fixture")
        candidate, tried = hit
        backward = _backward(task)
        cases.append(dict(task=task, reference=candidate, tried=tried, backward=backward,
                          obstruction=_obstruction(task, visible, backward),
                          collision=_collision(task, candidate["aux"]),
                          visible_control=_project(task, candidate)))
    if replay:
        replay_proofs(cases)
    summary = dict(machines=len(cases), old_helpers=len(d24search.AUX),
                   backward_depth=DEPTH, tried=sum(c["tried"] for c in cases))
    return dict(format=FORMAT, cases=cases, summary=summary)


def verify(report, replay=False):
    expected = build()
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("D2.7 history report differs from reconstruction")
    if replay:
        replay_proofs(expected["cases"])
    return dict(replayed=len(expected["cases"]) if replay else 0, summary=expected["summary"])
