"""Small exact checks behind Section 2 of notes/boolean-exhaustion.md.

1. The two ends of the exhaustion window. A block of s lit wires holds
   3^s - 1 at the tick that reads its top wire. Two lit wires 2s apart
   (wires 0 and 2s) hold (3^s + 1)/2.
2. The tail picks the representative. Wires 11110 then false is 15 and holds
   40 after five ticks. The same wires then true is -17 and holds 40 - 81.
3. Two machines on finite words. With w = x + 1 a tick drops the low wire,
   then triples the rest if the dropped wire was false and adds one to the
   rest if it was true. With u = -x - 1 (every wire complemented) a tick drops
   the low wire, then triples the rest if the dropped wire was false and does
   nothing more if it was true.
4. The cycles each machine reaches from all starts below a bound.

Run:  python3 finite_word_checks.py [IDENTITY_BOUND] [CYCLE_BOUND]
      python3 finite_word_checks.py 200000 20000
"""
import sys


def T(x):
    """Shortcut map on all integers."""
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def iterate(x, n):
    for _ in range(n):
        x = T(x)
    return x


def plus_one_machine(w):
    rest, low = w >> 1, w & 1
    return rest + 1 if low else 3 * rest


def complement_machine(u):
    rest, low = u >> 1, u & 1
    return rest if low else 3 * rest


def cycles(step, starts, limit=10**6):
    """Cycles reached from the given starts, each as a tuple from its minimum."""
    found = set()
    settled = set()
    for start in starts:
        path, seen, x = [], {}, start
        while x not in seen and x not in settled:
            seen[x] = len(path)
            path.append(x)
            x = step(x)
            assert len(path) < limit, start
        if x in seen:
            cycle = path[seen[x]:]
            k = cycle.index(min(cycle))
            found.add(tuple(cycle[k:] + cycle[:k]))
        settled.update(path)
    return sorted(found)


def main():
    identity_bound = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    cycle_bound = int(sys.argv[2]) if len(sys.argv) > 2 else 20000

    for s in range(1, 40):
        assert iterate(2**s - 1, s) == 3**s - 1
        assert iterate(1 + 2**(2 * s), 2 * s + 1) == (3**s + 1) // 2
    print("window ends: block of s wires holds 3^s - 1, wires 0 and 2s hold (3^s+1)/2, s < 40")

    assert iterate(15, 5) == 40 and iterate(-17, 5) == 40 - 81
    assert iterate(-17, 11) == -17
    print("tail: 15 holds 40 after five ticks, -17 holds 40 - 81 = -41, and -17 has period 11")

    for w in range(1, identity_bound):
        assert plus_one_machine(w) == T(w - 1) + 1
    for u in range(identity_bound):
        assert complement_machine(u) == -T(-u - 1) - 1
    print(f"both machine identities hold below {identity_bound}")

    print(f"cycles of the plus-one machine from starts 1 .. {cycle_bound - 1}:")
    for c in cycles(plus_one_machine, range(1, cycle_bound)):
        print("  ", " -> ".join(map(str, c)))
    print(f"cycles of the complement machine from starts 0 .. {cycle_bound - 1}:")
    for c in cycles(complement_machine, range(cycle_bound)):
        print("  ", " -> ".join(map(str, c)))


if __name__ == "__main__":
    main()
