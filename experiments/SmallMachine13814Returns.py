"""Reproduce the 13814 width-return diagnostic and one long-wait witness.

Run from the repository root with Python 3.10+. No external packages.
The sweep stops at 19 bits. The separate structured example is one seed.
"""
import json
from functools import cache

from SmallMachine13814Sync import F, LONG, P, Q, V, W, check_rows, parse


def ending(i, u):
    return u <= 1 or u == LONG[i]


def measure(i, u):
    """Ticks to next event and to smaller width or ending, and removals.

    Test before every operation, including between consecutive removals.
    The first drop can occur before any event. Keep the two times separate.
    """
    width = u.bit_length()
    t = k = 0
    first = result = None
    while True:
        end = ending(i, u)
        smaller = u.bit_length() < width
        ext = u % 32 in (V[i], W[i])
        if first is None and (end or ext):
            first = t
            assert t <= width + 32
        if result is None and (end or smaller):
            kind = ("both" if smaller else "ending") if end else "smaller"
            result = t, k, kind
        if first is not None and result is not None:
            return (first, *result)
        if ext:
            i, u = (i + (2 if u % 32 == V[i] else 3)) % 6, u // 32
            k += 1
        else:
            i, u, t = (i+1) % 6, F(u ^ Q[i]), t+1
        # Abort, never classify a timeout as a successful return.
        if t > 512:
            raise RuntimeError("incomplete observation")


def cuts(x):
    """Every cut of a seed, including those at the same instant."""
    for _ in range(max(13, x.bit_length()-1)+1):
        if x % 32 in P:
            break
        x = F(x)
    else:
        raise AssertionError("expected a first block at these widths")
    i, u = P.index(x % 32), x // 32
    yield i, u
    ticks = 0
    while not ending(i, u):
        if u % 32 in (V[i], W[i]):
            i, u = (i + (2 if u % 32 == V[i] else 3)) % 6, u // 32
            yield i, u
        else:
            i, u = (i+1) % 6, F(u ^ Q[i])
            ticks += 1
            if ticks > 512:
                raise RuntimeError("incomplete seed")


def report(pairs, observe):
    count = before = both = smaller = 0
    longest = excess = None
    wait = removals = 0
    for i, u in pairs:
        n = u.bit_length()
        w, t, k, kind = observe(i, u)
        count += 1
        before += kind == "ending"
        both += kind == "both"
        smaller += kind == "smaller"
        wait = max(wait, w)
        removals = max(removals, k)
        if longest is None or t > longest[0]:
            longest = t, i, u
        if excess is None or t - n > excess[0]:
            excess = t - n, i, u
    assert count == before + both + smaller
    return dict(count=count, ending_only=before, both=both, smaller_only=smaller,
                max_wait=wait, max_removals=removals, longest=longest, max_excess=excess)


def structured_example():
    """Check the entire integer after each tick independently of measure()."""
    u = 9 << 64
    seed = P[3] + 32*u
    x = seed
    events = []
    prev = 0
    seen = {}
    for t in range(190):
        if x in seen:
            entry = seen[x]
            assert entry == 183 and t - entry == 6
            assert events[0] == [0, "P", 3, 68]
            assert [(row[0], row[1]) for row in events[1:]] == [
                (tick, "W") for tick in range(68, 184, 5)]
            assert max(y for y in seen if seen[y] >= entry).bit_length() == 126
            assert measure(3, u) == (68, 126, 12, "smaller")
            return dict(seed=seed, initial_width=68, event_rows=events,
                        drop_tick=126, width_at_drop=67, entry=entry, period=t-entry)
        seen[x] = t
        blocks = parse(x)
        assert len(blocks) >= prev
        for block, phase, high in blocks[prev:]:
            events.append([t, block, phase, high.bit_length()])
        prev = len(blocks)
        _, i, r = blocks[-1]
        assert ending(i, r) == (t >= 183)
        if t in (60, 100, 126):
            assert r.bit_length() == {60: 128, 100: 94, 126: 67}[t]
        if t < 126:
            assert r.bit_length() >= u.bit_length()
        x = F(x)
    raise AssertionError("missing witness")


def main():
    check_rows()
    # Count every occurrence in the seed survey, including repeated pairs.
    observe = cache(measure)
    seeds = {n: report((p for x in range(1 << (n-1), 1 << n) for p in cuts(x)), observe)
             for n in range(12, 20)}
    unique = observe.cache_info().currsize
    observe.cache_clear()
    # A different denominator. Every pair is realized by P[i] + 32*u.
    phases = {}
    for n in range(20):
        lo = 1 << (n-1) if n else 0
        phases[n] = report(((i, u) for u in range(lo, 1 << n) for i in range(6)), measure)
    assert sum(row["count"] for row in phases.values()) == 6 * 2**19
    print(json.dumps(dict(cuts_by_seed_width=seeds, distinct_pairs=unique,
                          by_remainder_width=phases, witness=structured_example()), indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep all checks enabled.")
    main()
