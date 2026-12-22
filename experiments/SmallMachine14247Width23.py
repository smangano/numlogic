"""Counterexample to the strengthened five-letter test just beyond the Lean range.

Run python3 -B experiments/SmallMachine14247Width23.py.  At the cut after
n ticks the budget remaining is n+3.  We need just one admitted list that
misses this budget.  Separately we check *every* actual padded list at n=23.
The admitted list (BCCBCCCCCC)^2 BCC takes 32 ticks after the cut,
versus at most 22 for real lists. This defeats the 26-tick test at n=23.
It leaves larger constants and the true all-width deadline open.
"""
from pathlib import Path
import sys

CLAUDE = Path(__file__).resolve().parents[1] / "claude"
sys.path[:0] = [str(CLAUDE / "machines"), str(CLAUDE / "review" / "checks")]
from lists_14247 import C, F, extend, raw, stack


N = 23
WITNESS = "BCCBCCCCCC" * 2 + "BCC"


def windows(word, size):
    for i in range(len(word) - size + 1):
        yield word[i:i+size]


def admitted(word, allowed):
    return (len(word) == N and word[-1] in "BC"
            and all(w in allowed for w in windows(word, 5))
            and not any(w == w[:3]*3 and len(set(w[:3])) > 1
                        for w in windows(word, 9)))


def reachable():
    # Keep one seed per list. The next list depends only on the old
    # list and the newly supplied bit, so merging equal lists is exact.
    layer = {(): 0}
    sources = {}
    for n in range(1, N+1):
        following = {}
        for states, x in layer.items():
            for b in (0, 1):
                key = extend(states, b)
                seed = x + (b << (n-1))
                following[key] = min(seed, following.get(key, seed))
        layer = following
        if n <= 16:  # The original pooled test in lists_14247.py.
            for states, x in layer.items():
                for block in windows("".join("ABC"[q] for q in states), 5):
                    sources.setdefault(block, (n, x))
    return {"".join("ABC"[q] for q in s): x for s, x in layer.items()}, sources


def output(word):
    x = 0
    for letter in word:
        x = raw("ABC".index(letter), x)
    return x


def main():
    real, sources = reachable()
    if WITNESS in real or not admitted(WITNESS, sources):
        raise ValueError("expected an admitted but unreachable witness")
    for block in sorted(set(windows(WITNESS, 5))):
        print(block, "occurs at (padded width, seed)", sources[block])

    x = output(WITNESS)
    if x != stack(tuple("ABC".index(q) for q in WITNESS)):
        raise ValueError("raw scans disagree with the stacked scanner")
    path = [x]
    for _ in range(32):
        path.append(F(path[-1]))
    if (x, path[N+3], path[32]) != (494262109, 245, 29) or any(y in C for y in path[:32]):
        raise ValueError("unexpected witness trajectory")
    print(WITNESS, "produces", x, "at the cut")
    print(f"After {N+3} ticks the value is {path[N+3]}. First hit at tick 32 is {path[32]}.")

    # Replay one actual input for each reachable list, checking the
    # moving-cut calculation against genuine ticks of the machine.
    outputs = set()
    for word, seed in real.items():
        y = seed
        for _ in range(N):
            y = F(y)
        if not admitted(word, sources) or output(word) != y:
            raise ValueError(f"actual list failed at seed {seed}")
        outputs.add(y)
    outside = outputs - C
    latest = 0
    while outside and latest < N+3:
        outside = {F(y) for y in outside} - C
        latest += 1
    if outside or (len(sources), len(real), len(outputs), latest) != (74, 4542, 201, 22):
        raise ValueError("unexpected reachable-list control")
    print(len(real), "actual lists,", len(outputs), "outputs, latest hit after", latest, "ticks")


if __name__ == "__main__":
    main()
