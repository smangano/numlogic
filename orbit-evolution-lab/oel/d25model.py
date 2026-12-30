"""Supervised parent preferences. A model sees candidate syntax only."""
from collections import defaultdict
from random import Random

from . import d2journal, d24search

FEATURES = [
    "One clause", "Three clauses", "State guard", "Modulus 2", "Modulus 3",
    "Helper H", "L and R together", "Opposite signs", "Magnitude 2",
    "Negative bound", "Zero bound", "Positive bound",
]


def features(candidate):
    cs = candidate["clauses"]
    return list(map(int, (
        len(cs) == 1, len(cs) == 3,
        any(g != -1 for g, *_ in cs),
        any(c[4] == 2 for c in cs),
        any(c[4] == 3 for c in cs),
        any(c[3] for c in cs),
        any(c[1]*c[2] != 0 for c in cs),
        any(c[1]*c[2] < 0 for c in cs),
        any(max(map(abs, c[1:4])) == 2 for c in cs),
        any(m == 0 and d < 0 for *_, m, d in cs),
        any(m == 0 and d == 0 for *_, m, d in cs),
        any(m == 0 and d > 0 for *_, m, d in cs),
    )))


def _labels(rows):
    """Shuffle only extra labels, keeping each task's count and winners fixed."""
    winners = {i for i, row in enumerate(rows) if row["winner"]}
    retained = {i for i, row in enumerate(rows) if row["retained"]} - winners
    pools = defaultdict(list)
    for i, row in enumerate(rows):
        if i not in winners:
            pools[row["task"]].append(i)
    shuffled = set()
    for name, pool in pools.items():
        rng = Random(int(d2journal.digest(["d25-shuffle", name]), 16))
        shuffled.update(rng.sample(pool, sum(i in retained for i in pool)))
    return dict(winners=winners, retained=winners | retained, shuffled=winners | shuffled)


def _per_mille(num, den):
    """Round 1000*num/den to nearest, halves away from zero."""
    return (-1 if num < 0 else 1) * ((2000*abs(num)+den)//(2*den))


def _weights(vectors, positives):
    p, n = len(positives), len(vectors)-len(positives)
    if not p or not n:
        return [0]*len(FEATURES)
    result = []
    for column in zip(*vectors):
        hits = sum(column[i] for i in positives)
        other = sum(column)-hits
        result.append(_per_mille(hits*n-other*p, p*n))
    return result


def fit(rows, held, training):
    """Fit once on an already deduplicated training fold."""
    if set(held) & set(training) or any(row["task"] not in training for row in rows):
        raise ValueError("test task cannot enter training")
    labels = _labels(rows)
    vectors = [features(row["candidate"]) for row in rows]
    wins = len(labels["winners"])
    return dict(held=held[:], training=training[:], examples=len(rows), winners=wins,
                retained=len(labels["retained"])-wins,
                weights={key: _weights(vectors, pos) for key, pos in labels.items()})


def tournament(method, model, votes):
    """Only the tournament changes. Preserve the archive and D2.4 tie-breaks."""
    def vote(row):
        if method == "guided":
            return row["score"]
        if method == "cheap":
            return -sum(map(d24search._cost, row["candidate"]["clauses"]))
        return sum(x*w for x, w in zip(features(row["candidate"]), model["weights"][method]))

    def choose(slot, a, b):
        default = max(a, b, key=d24search._rank)
        x, y = vote(a), vote(b)
        chosen = default if x == y else (a if x > y else b)
        votes.append([slot, a["i"], b["i"], default["i"], chosen["i"], x, y])
        return chosen
    return choose
