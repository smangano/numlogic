"""D1 finite probes for typed claims. No table data enters the sampler.

Use independent Random string seeds D1/probes/{seed}/{phase}/tails and
D1/probes/{seed}/{phase}/{arity}/{guard}. Draw entire sibling pairs 2t,2t+1
and reserve them together, even across guards. Fit takes all x < 32 then
cycles widths 6..32, challenge takes the unreserved x < 256 then cycles
9..96. At each width take the bottom, top and then uniform unused tails.
These are stratified stress tests, not an estimate of a failure probability.

Take eligible x in this order. For pairs, cross the first eight seeds
exhaustively under the guard. For subsequent x, mix diagonal, sibling,
equal-width, small and unrestricted partners as allowed by the guard.
Shuffle each finished panel once. S and T share unary panels. Contrast uses
the first 64 fitting rows. The claim fixes all horizons, so challenge goes
wider but cannot go later without changing the question.

Memoize scanner paths within one phase and pool. Build observation columns
lazily for a whole panel. Only comparisons actually reached count as tried,
including the fourth failure. Unused column entries do not count as probes.
"""
from collections import Counter, defaultdict
import operator
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from oel import scanner
sys.path.pop(0)


TARGET = {"fit": 256, "challenge": 2560, "contrast": 64}
_COMPARE = {"=": operator.eq, "<": operator.lt, "<=": operator.le}


def _eligible(guard, x, y):
    if guard == "-":
        return True
    if guard == "even":
        return x % 2 == 0
    if guard == "odd":
        return x % 2 == 1
    if guard == "wide":
        return x >= 4
    if guard == "tail":
        return x // 2 == y // 2
    if guard == "width":
        return x.bit_length() == y.bit_length()
    raise ValueError("unknown guard")


def violates(tables, claim, x, y):
    """Raw witness replay for a typed claim, independent of columns and paths."""
    scope, a, b, guard, op, left, right = claim
    if type(x) is not int or type(y) is not int or min(x, y) < 0:
        raise ValueError("expected natural inputs")
    if (scope != "P" and x != y) or not _eligible(guard, x, y):
        return False

    def read(term):
        if term in ("0", "1", "2"):
            return int(term)
        kind, label, k, var = term.removeprefix("+")
        rows = tables[{"A": a, "B": b}[label]]
        z = scanner.orbit(rows, {"x": x, "y": y}[var], int(k))[-1]
        return {"v": z, "w": z.bit_length() + term.startswith("+"),
                "l": z % 4, "h": int(bin(z)[2:4], 2), "p": z.bit_count()}[kind]

    lhs, rhs = read(left), read(right)
    return {"=": lhs != rhs, "<": lhs >= rhs, "<=": lhs > rhs}[op]


def _seeds(seed, phase, reserved):
    """Return both siblings for each of TARGET[phase] distinct tails."""
    rng = Random(f"D1/probes/{seed}/{phase}/tails")
    lo, hi = (6, 32) if phase == "fit" else (9, 96)
    tails = [t for t in range(1 << (lo - 2)) if t not in reserved]
    taken = reserved.union(tails)
    turn = 0
    while len(tails) < TARGET[phase]:
        for width in range(lo, hi + 1):
            start = 1 << (width - 2)
            end = 2 * start - 1
            if turn < 2:
                t = start if not turn else end
                while t in taken:
                    t += 1 if not turn else -1
            else:
                t = rng.randint(start, end)
                while t in taken:
                    t = rng.randint(start, end)
            tails.append(t)
            taken.add(t)
            if len(tails) == TARGET[phase]:
                break
        turn += 1
    return tuple(x for t in tails for x in (2*t, 2*t+1))


def _pairs(seeds, guard, rng):
    small = seeds[:8]
    for x in small:
        for y in small:
            if _eligible(guard, x, y):
                yield x, y

    widths = defaultdict(list)
    for x in seeds:
        widths[x.bit_length()].append(x)
    for i, x in enumerate(x for x in seeds[8:] if _eligible(guard, x, x)):
        # The odd period prevents always pairing one parity with the same mode.
        mode = i % 17
        if mode == 0:
            y = x
        elif guard == "tail" or mode == 1:
            y = x ^ 1
        elif guard == "width" or mode in (2, 3):
            group = widths[x.bit_length()]
            y = rng.choice(group)
            while len(group) > 2 and y // 2 == x // 2:
                y = rng.choice(group)
        elif mode == 4:
            y = rng.choice(small)
        else:
            y = rng.choice(seeds)
        yield x, y


def _tick(rows, x):
    # Emit the full word as an integer, then drop its low bit.
    q = word = 0
    for i in range(x.bit_length() + 2):
        q, bit = rows[2*q + ((x >> i) & 1)]
        word |= bit << i
    return word >> 1


def _observe(kind, values):
    if kind == "v":
        return values
    if kind == "w":
        return tuple(map(int.bit_length, values))
    if kind == "+w":
        return tuple(v.bit_length() + 1 for v in values)
    if kind == "p":
        return tuple(map(int.bit_count, values))
    if kind == "l":
        return tuple(v & 3 for v in values)
    if kind == "h":
        return tuple(v >> max(0, v.bit_length() - 2) for v in values)
    raise ValueError("unknown observation")


class Pool:
    """Private deterministic inputs, shared columns and accounting for one run."""

    def __init__(self, tables, seed):
        if type(seed) is not int:
            raise ValueError("expected an integer seed")
        self.seed = seed
        self.tables = tuple(scanner.table(list(map(list, rows))) for rows in tables)
        self._seeds = {}
        self._panels = {}
        self._paths = {phase: defaultdict(dict) for phase in TARGET}
        self._columns = {}
        self._screens = Counter()
        self._prefix = Counter()
        self._tried = Counter()
        self._tables_used = defaultdict(set)
        self._horizons = defaultdict(Counter)
        self._axis_prefix = Counter()

    def rows(self, scope, guard, phase):
        """Ordered immutable rows, with y = x for unary panels."""
        pair = scope == "P"
        key = phase, pair, guard
        if key in self._panels:
            return self._panels[key]
        if phase == "contrast":
            rows = self.rows(scope, guard, "fit")[:TARGET[phase]]
        else:
            if "fit" not in self._seeds:
                self._seeds["fit"] = _seeds(self.seed, "fit", set())
            if phase == "challenge" and phase not in self._seeds:
                blocked = {x // 2 for x in self._seeds["fit"]}
                self._seeds[phase] = _seeds(self.seed, phase, blocked)
            seeds = self._seeds[phase]
            rng = Random(f"D1/probes/{self.seed}/{phase}/{1 + pair}/{guard}")
            stream = _pairs(seeds, guard, rng) if pair else (
                (x, x) for x in seeds if _eligible(guard, x, x))
            rows = [next(stream) for _ in range(TARGET[phase])]
            rng.shuffle(rows)
            rows = tuple(rows)
        if len(set(rows)) != TARGET[phase] or any(
                not _eligible(guard, x, y) for x, y in rows):
            raise AssertionError("duplicate or ineligible probe")
        self._panels[key] = rows
        return rows

    def _column(self, panel, rows, a, b, term):
        k = int(term[-2]) if len(term) > 1 else 0
        table = (a if term[-3] == "A" else b) if k else None
        key = panel, table, term
        if key not in self._columns:
            if len(term) == 1:
                result = (int(term),) * len(rows)
            else:
                axis = int(term[-1] == "y")
                values = tuple(row[axis] for row in rows)
                if k:
                    paths = self._paths[panel[0]][table]
                    for x in values:
                        path = paths.setdefault(x, [x])
                        while len(path) <= k:
                            path.append(_tick(self.tables[table], path[-1]))
                    values = tuple(paths[x][k] for x in values)
                result = _observe(term[:-3], values)
            self._columns[key] = result
        return self._columns[key]

    def screen(self, claim, phase):
        """Compare distinct eligible rows until the target or fourth failure."""
        scope, a, b, guard, op, left, right = claim
        rows = self.rows(scope, guard, phase)
        panel = phase, scope == "P", guard
        lhs = self._column(panel, rows, a, b, left)
        rhs = self._column(panel, rows, a, b, right)
        failures, witness = 0, None
        for tried, ok in enumerate(map(_COMPARE[op], lhs, rhs), 1):
            if not ok:
                failures += 1
                if failures == 1:
                    witness = list(rows[tried - 1])
                    if not violates(self.tables, claim, *witness):
                        raise AssertionError("witness replay failed")
                if failures == 4:
                    break
        key = phase, scope, guard
        self._screens[key] += 1
        self._tried[key] += tried
        self._prefix[key] = max(tried, self._prefix[key])
        self._tables_used[phase].add(a)
        if scope == "T":
            self._tables_used[phase].add(b)
        for term in (left, right):
            if len(term) > 1:
                k = int(term[-2])
                self._horizons[phase][k] += tried
                axis = panel, int(term[-1] == "y"), k
                self._axis_prefix[axis] = max(tried, self._axis_prefix[axis])
        return {"target": len(rows), "tried": tried, "eligible": tried,
                "out_of_scope": 0, "repeated": 0, "unevaluated": len(rows) - tried,
                "failures": failures, "complete": tried == len(rows),
                "witness": witness, "replayed": True if witness else None}

    def stats(self):
        """Report observed units, not merely scheduled rows or cache sizes.

        Distinct probes count ordered assignments by arity, pooling guards and
        table bindings. Term observations count both sides at their own k,
        including k=0 but excluding literals. Distinct seeds count input
        numbers, including both coordinates in P. Computed scanner steps
        separately count path work, excluding independent witness replays.
        """
        result = {}
        for phase in TARGET:
            probes, groups = set(), {}
            for key, n in self._prefix.items():
                p, scope, guard = key
                if p != phase:
                    continue
                rows = self.rows(scope, guard, phase)[:n]
                probes.update((scope == "P", x, y) for x, y in rows)
                groups[f"{scope} {guard}"] = {
                    "screens": self._screens[key], "eligible": self._tried[key],
                    "distinct_probes": n}
            seeds = {z for _, x, y in probes for z in (x, y)}
            starts = defaultdict(set)
            for (panel, axis, k), n in self._axis_prefix.items():
                if panel[0] == phase:
                    starts[k].update(row[axis] for row in self._panels[panel][:n])
            ticks = sorted(starts)
            result[phase] = {
                "screens": sum(g["screens"] for g in groups.values()),
                "eligible": sum(g["eligible"] for g in groups.values()),
                "distinct_probes": len(probes), "distinct_seeds": len(seeds),
                "distinct_tables": len(self._tables_used[phase]),
                "widths": sorted({x.bit_length() for x in seeds}),
                "distinct_ticks": len(ticks), "horizons": ticks,
                "observations_by_tick": {str(k): self._horizons[phase][k] for k in ticks},
                "distinct_seeds_by_tick": {str(k): len(starts[k]) for k in ticks},
                "scanner_steps": sum(len(path) - 1 for paths in self._paths[phase].values()
                                     for path in paths.values()),
                "by_scope_guard": groups}
        return result
