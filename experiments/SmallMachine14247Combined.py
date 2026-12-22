"""Exhaustive width-23 test of the three restrictions on lists for 14247.

Run python3 -B experiments/SmallMachine14247Combined.py from the repo root.
The finite counts are independent of the single counterexample checked in Lean.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

CLAUDE = Path(__file__).resolve().parents[1] / "claude"
sys.path[:0] = [str(CLAUDE / "machines"), str(CLAUDE / "review" / "checks")]
from lists_14247 import C, F, extend, raw, stack


N = 23
WITNESS = "BAAACBCCCBCCBCCCBCBCCCB"


def windows(word, k):
    for i in range(len(word)-k+1):
        yield word[i:i+k]


def reachable():
    """One seed per list suffices because extending depends only on this list."""
    layer = {(): 0}
    blocks = set()
    for n in range(1, N+1):
        children = {}
        for states, seed in layer.items():
            for bit in (0, 1):
                children.setdefault(extend(states, bit), seed + (bit << (n-1)))
        layer = children
        if n <= 16:
            for states in layer:
                blocks.update(windows("".join("ABC"[q] for q in states), 5))
        if n == 8:
            endings = {"".join("ABC"[q] for q in states) for states in layer}
    real = {"".join("ABC"[q] for q in s): x for s, x in layer.items()}
    return blocks, endings, real


def admitted(word, blocks, endings):
    return (len(word) == N and word[-8:] in endings
            and all(w in blocks for w in windows(word, 5))
            and not any(w == w[:3]*3 and len(set(w[:3])) > 1 for w in windows(word, 9)))


def count_outputs(blocks, endings):
    """Count lists by their output on zero, preserving multiplicities.

    When extending to the right, only the last eight letters can affect a
    new five- or nine-letter test. Equal tails with equal raw outputs also
    have identical output on every continuation. In the last eight positions
    we prune as soon as the proposed ending has no legal completion.
    """
    @lru_cache(None)
    def choices(tail):
        result = []
        for q, letter in enumerate("ABC"):
            w = tail + letter
            if len(w) >= 5 and w[-5:] not in blocks:
                continue
            if len(w) == 9 and w[:3] == w[3:6] == w[6:] and len(set(w[:3])) > 1:
                continue
            result.append((w[-8:], q))
        return result

    scan = lru_cache(None)(raw)
    counts = {("", 0): 1}
    for n in range(1, N+1):
        k = n - (N-8)
        if k > 0:
            prefixes = {s[:k] for s in endings}
        following = Counter()
        for (tail, x), count in counts.items():
            for next_tail, q in choices(tail):
                if k > 0 and next_tail[-k:] not in prefixes:
                    continue
                following[next_tail, scan(q, x)] += count
        counts = following
    outputs = Counter()
    for (tail, x), count in counts.items():
        if tail not in endings:
            raise ValueError("invalid ending survived")
        outputs[x] += count
    return outputs


def itinerary(x):
    """Stop on the first visit. Raise if the finite replay budget runs out."""
    path = [x]
    while path[-1] not in C:
        if len(path) > 100:
            raise ValueError(f"no entry in 100 ticks from {x}")
        path.append(F(path[-1]))
    return path


def main():
    blocks, endings, real = reachable()
    if (len(blocks), len(endings), len(real)) != (74, 36, 4542):
        raise ValueError("unexpected reachability counts")
    print(len(blocks), "five-letter blocks and", len(endings), "eight-letter endings")
    outputs = count_outputs(blocks, endings)
    actual = Counter()
    for word, seed in real.items():
        if not admitted(word, blocks, endings):
            raise ValueError(f"rejected reachable list at seed {seed}")
        y = seed
        for _ in range(N):
            y = F(y)
        if y != stack(tuple("ABC".index(q) for q in word)):
            raise ValueError(f"stack mismatch at seed {seed}")
        actual[y] += 1
    if actual - outputs:
        raise ValueError("admitted outputs fail to cover reachable ones")

    times = {x: len(itinerary(x))-1 for x in outputs}
    for label, group in [("admitted", outputs), ("reachable", actual)]:
        late = {x: c for x, c in group.items() if times[x] > N+3}
        worst = max(times[x] for x in group)
        print(label, "lists", sum(group.values()), "outputs", len(group),
              "late lists", sum(late.values()), "late outputs", len(late),
              "latest entry", worst, "lists at maximum",
              sum(c for x, c in group.items() if times[x] == worst))

    if WITNESS in real or not admitted(WITNESS, blocks, endings):
        raise ValueError("expected an admitted but unreachable witness")
    value = stack(tuple("ABC".index(q) for q in WITNESS))
    path = itinerary(value)
    if (value, path[N+3], len(path)-1, path[-1]) != (7665571, 509, 36, 29):
        raise ValueError("witness disagrees with the Lean certificate")
    if times[value] != max(times.values()):
        raise ValueError("witness does not attain the maximum")
    print(WITNESS, "produces", value, "at the cut")
    print(f"After {N+3} ticks the value is {path[N+3]}. First hit at tick 36 is {path[36]}.")


if __name__ == "__main__":
    main()
