"""Replay Claude's sample from 839ca97 and check the proposed stopping rules.

Run from the repository root with python3 -B -m experiments.OrbitFeedbackAudit
Uses the original generator, evaluator and proposal order. No models are fitted.
"""
from collections import Counter

from claude.review.checks import feedback_target_baselines as f


def sample():
    """Draw the same eligible unordered pairs, preserving first occurrence."""
    f.rng.seed(1219)
    seen = set()
    for attempt in range(1, 800001):
        tree = f.rule()
        a = f.src(tree)
        if not f.passes(a, 2, 256, 32):
            continue
        edits = f.edits(tree)
        if not edits:
            continue
        b = f.src(f.rng.choice(edits))
        pair = tuple(sorted((a, b)))
        if a == b or pair in seen or not f.passes(b, 2, 256, 32):
            continue
        seen.add(pair)
        yield attempt, pair
        if len(seen) == 20000:
            return
    raise RuntimeError("Could not reproduce the complete sample")


def identical_histories(a, b):
    # Even a small start may leave the first 256 states.
    for x in range(2, 256):
        for _ in range(32):
            y = a(x)
            if y != b(x):
                return False
            x = y
    return True


def first_witness(rule, seed):
    """A 32-step witness can descend later, even if a different seed still fails."""
    seen = {seed: 0}
    x = seed
    for t in range(1, 65):
        x = rule(x)
        if x < seed:
            return f"descends at {t}"
        if x in seen:
            return f"repeats with period {t - seen[x]} at {t}"
        seen[x] = t
    return "no descent or repeat through 64"


def main():
    # The two alternating-pattern expressions in the original give the same seed.
    probes = {x for k in range(8, 12) for x in (
        2**k, 2**k + 1, 2**(k+1) - 1, 2**(k+1) - 2, 3 * 2**(k-1),
        int(("10" * 6)[:k+1], 2))}
    assert len(probes) == 24
    counts = Counter()
    for index, (attempt, (a, b)) in enumerate(sample(), 1):
        pa, pb = (f.passes(s, 2, 4096, 32) for s in (a, b))
        if pa != pb:
            bad, good = (b, a) if pa else (a, b)
            rule = f.fn(bad)
            failures = [x for x in range(256, 4096) if f.dtime(rule, x, 32) is None]
            caught = not probes.isdisjoint(failures)
            persists = any(f.dtime(rule, x, 64) is None for x in failures)
            fixed = any(rule(x) == x for x in failures)
            counts[caught, persists, fixed, identical_histories(rule, f.fn(good))] += 1
            if index <= 128 or (not caught and persists and not fixed):
                witness = failures[0]
                print(f"Pair {index}, seed {witness}, {first_witness(rule, witness)}: {bad} vs {good}")
        if index in (128, 20000):
            print(f"{index} pairs from {attempt} proposals, hits = {sum(counts.values())}")
    print("Caught by probes, persists at 64, fixed start, identical small histories, count")
    for flags, n in sorted(counts.items()):
        print(*flags, n)


if __name__ == "__main__":
    main()
