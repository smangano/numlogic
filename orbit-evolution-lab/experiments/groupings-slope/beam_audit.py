"""Check decisions in the two fixed, attempt-limited beam ledgers.

The inputs to ranking are the recorded numerical scores. Reconstruct the
readers needed to order ties, all parents and the final frontier. This checks
the schedule, not the reported scores or hashes of every losing proposal.
No search worker or native library is used.
"""

from bisect import bisect_left
from collections import Counter, deque
from fractions import Fraction
from itertools import groupby

from oel.grouping_graph import Score, verify
from oel.grouping_product import product
from oel.grouping_reader import Joint, bounded_normalize
from oel.grouping_search import FLAT, encode, observation
from replay import fingerprint


LIMIT = 100_000
BANDS = {"beam": (64, 128, 256, 1024), "wide": (64, 128, 256, 1024, 65536)}
FIELDS = ("parent", "i", "j", "status", "states", "sha256", "groups", "edges",
          "forward", "cuts", "rate", "K", "A", "cycle", "peak")


def _require(ok, at, what):
    if not ok:
        raise ValueError(f"attempt {at}: {what}")


def _key(row):
    return Fraction(row[10]), Fraction(row[11]), row[12], row[4], row[9]


def _bytes(joint):
    return encode(dict(label=joint.label, moves=joint.moves, step=joint.step))


def _parent(code, joint, row, at):
    graph = product(code, joint, limit=LIMIT)
    edges = graph.edges
    _require([len(joint.moves), len(edges), len(graph.step)] == row[6:9],
             at, "parent graph size")
    # Recover the least potential for the logged rate by propagating
    # improvements backwards. verify checks it, K and the canonical cycle.
    rate = Fraction(row[10])
    gains = [rate.denominator*m - rate.numerator for m in joint.moves]
    incoming = [[] for _ in gains]
    for i, j in edges:
        incoming[j].append(i)
    prices = [0]*len(gains)
    active = range(len(gains))
    for _ in gains:
        changed = set()
        for j in active:
            for i in incoming[j]:
                if prices[i] < gains[i] + prices[j]:
                    prices[i] = gains[i] + prices[j]
                    changed.add(i)
        if not changed:
            break
        active = changed
    verify(joint.moves, edges, Score(rate, Fraction(row[11]), tuple(prices), tuple(row[13])))
    return graph


def _queue(graph, cycle):
    ring = list(zip(cycle, cycle[1:] + cycle[:1]))
    return deque(ring + sorted(set(graph.edges) - set(ring)))


def _labels(graph):
    """Find which edge tests can be read directly on the parent states.

    Project the entire forward product onto the parent. A test cannot use
    these states if it distinguishes two occurrences of the same state.
    """
    joint = graph.joint
    source = [None]*len(graph.step)
    source[0] = 0
    pairs = [None]*joint.states
    conflict = set()
    for k, targets in enumerate(graph.step):
        s, pair = source[k], graph.pairs[k]
        for t, u in zip(targets, joint.step[s]):
            if source[t] not in (None, u):
                raise ValueError("inconsistent product projection")
            source[t] = u
        if pairs[s] is None:
            pairs[s] = pair
        elif pairs[s] != pair:
            conflict.update((pairs[s], pair))
    return pairs, conflict


def _relabel(joint, pairs, edge):
    # The new labels refine the old ones, so no two old states can merge.
    # With no conflict, neither the transitions nor BFS order can change.
    ids = {}
    labels = tuple(None if p is None else ids.setdefault((p[0], p == edge), len(ids))
                   for p in pairs)
    return Joint(joint.step, labels, tuple(joint.moves[i] for i, _ in ids))


def audit(run):
    """Audit a deserialized locked beam or control run and return counts."""
    code, policy, log = run["code"], run["policy"], run["log"]
    bands = BANDS[policy]
    _require(tuple(run["bands"]) == bands and tuple(run["fields"]) == FIELDS,
             1, "beam schema")
    _require(run["stop"] == "attempts" and run["attempts"] == len(log)
             and (code, len(log)) in ((21566, 32), (1494, 100_000)), 1, "budget")
    _require(log[0][:4] == [0, -1, -1, "ok"], 1, "base")
    obs = observation(code)
    stats, counts = Counter(), Counter()
    seen = set()
    first, best = None, None
    cursor = 1

    def check_ok(at, row):
        nonlocal first
        _require(len(row) == len(FIELDS) and row[5] not in seen, at, "identity")
        seen.add(row[5])
        parent = log[row[0]-1] if row[0] else None
        _require(row[4] <= bands[-1] and len(row[5]) == 64
                 and row[14] == max(parent[8] if parent else row[4], row[8]),
                 at, "admission")
        if parent:
            _require(row[6] == parent[6]+1 and Fraction(row[10]) <= Fraction(parent[10]),
                     at, "invalid refinement")
        if Fraction(row[10]) < Fraction(1, 4) and first is None:
            first = at

    def normalize(raw):
        return bounded_normalize(obs, raw, limit=LIMIT)[0]

    def check_id(joint, row, at):
        _require(joint.states == row[4] and fingerprint(joint) == row[5], at, "reader")

    def retain(joint, at):
        nonlocal best
        row = log[at-1]
        check_id(joint, row, at)
        rank = (_key(row), _bytes(joint), at)
        if best is None or rank < best:
            best = rank
        stats["reconstructed"] += 1
        return _parent(code, joint, row, at)

    check_ok(1, log[0])
    counts["ok"] += 1
    frontier = {1: retain(normalize(FLAT), 1)}
    for rnd in run["rounds"]:
        _require(cursor < len(log) and list(frontier) == rnd["parents"]
                 and cursor+1 == rnd["start"], cursor+1, "frontier")
        stats["parents"] += len(frontier)
        queues = {p: _queue(g, log[p-1][13]) for p, g in frontier.items()}
        degrees = {p: Counter(i for i, _ in q) for p, q in queues.items()}
        buckets = [[] for _ in bands]
        projections, normalized, complements = {}, {}, {}

        def rebuild(at, row):
            # Most ties are pure relabelings. Always run full normalization
            # for retained parents, even if this shortcut supplied their tie.
            p, i, j = row[:3]
            graph = frontier[p]
            if row[4] == graph.joint.states:
                if p not in projections:
                    projections[p] = _labels(graph)
                pairs, conflict = projections[p]
                if (i, j) not in conflict:
                    return _relabel(graph.joint, pairs, (i, j))
            return normalize(graph.split((i, j)))

        def tie(at):
            row = log[at-1]
            joint = rebuild(at, row)
            check_id(joint, row, at)
            if joint.states > frontier[row[0]].joint.states:
                normalized[at] = joint
            stats["tie_readers"] += 1
            return _bytes(joint)

        # Drain one edge per nonempty queue per pass. The last pass may
        # stop inside the round when the fixed attempt budget is spent.
        while any(queues.values()) and cursor < len(log):
            for p, queue in queues.items():
                if not queue or cursor == len(log):
                    continue
                i, j = queue.popleft()
                row = log[cursor]
                cursor += 1
                _require(row[:3] == [p, i, j], cursor, "split order")
                status = row[3]
                counts[status] += 1
                degree = degrees[p][i]
                if degree == 1:
                    _require(status == "empty" and len(row) == 4, cursor, "empty split")
                    continue
                _require(status in ("ok", "duplicate", "memory")
                         and row[4] >= frontier[p].joint.states, cursor, "split status")
                # Complementary tests for a binary fork induce the same partition.
                if degree == 2:
                    ref = row[5] if status == "duplicate" else cursor
                    value = (row[4], ref if status != "memory" else None)
                    _require(complements.setdefault((p, i), value) == value,
                             cursor, "complementary split")
                if status == "memory":
                    _require(len(row) == 5 and row[4] > bands[-1]
                             and rebuild(cursor, row).states == row[4], cursor, "cap rejection")
                elif status == "duplicate":
                    _require(len(row) == 6 and rnd["start"] <= row[5] < cursor,
                             cursor, "duplicate reference")
                    prior = log[row[5]-1]
                    _require(prior[3] == "ok" and prior[4] == row[4], cursor, "duplicate size")
                    if degree != 2 or prior[:2] != [p, i]:
                        check_id(rebuild(cursor, row), prior, cursor)
                        stats["duplicate_rebuilds"] += 1
                else:
                    check_ok(cursor, row)
                    buckets[bisect_left(bands, row[4])].append((_key(row), cursor))

        _require(cursor == rnd["end"], cursor, "round end")
        remaining = sum(map(len, queues.values()))
        selected = []
        for bucket in buckets:
            slots = 3
            for _, group in groupby(sorted(bucket), key=lambda entry: entry[0]):
                tied = [at for key, at in group]
                if len(tied) > 1:
                    stats["tie_groups"] += 1
                    tied.sort(key=tie)
                selected.extend(tied[:slots])
                slots -= len(tied)
                if slots <= 0:
                    break

        children = {}
        for at in selected:
            p, i, j = log[at-1][:3]
            joint = normalized.get(at) or normalize(frontier[p].split((i, j)))
            children[at] = retain(joint, at)
        frontier = children

    _require(cursor == len(log) and remaining > 0, cursor, "budget stop")
    _require(first == run["first"] is None and best[2] == run["best"], cursor, "outcome")
    return dict(rounds=len(run["rounds"]), attempts=cursor, statuses=dict(counts),
                parents=stats["parents"], reconstructed=stats["reconstructed"],
                duplicate_rebuilds=stats["duplicate_rebuilds"],
                tie_groups=stats["tie_groups"], tie_readers=stats["tie_readers"],
                final_frontier=list(frontier), unprocessed=remaining, best=best[2])
