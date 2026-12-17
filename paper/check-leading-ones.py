"""Small common miss for two-state comparisons, using only Python 3.

The general Lean bound q²+q³ is deliberately conservative. For this
example there are only three common leading ones. Check the one place
in the proof of Tail.rejects where the longer run would be needed.
"""
from itertools import product


def shortcut(n):
    return (3*n+1)//2 if n % 2 else n//2


def compose(a, b):
    return {(i, k) for i, j in a for l, k in b if j == l}


def check():
    orbit = [937]
    for _ in range(9):
        orbit.append(shortcut(orbit[-1]))
    x, y = orbit[0], orbit[-1]
    assert min(orbit) > 1 and y == 4009
    assert bin(x)[2:] == "1110101001"
    assert bin(y)[2:] == "11" + bin(x)[2:]

    # After the cut in TailCut, either at least two input ones remain
    # (Tail.ray and Tail.no_ray apply), or all five output ones remain
    # with zero or one input ones. In the latter case delete two output
    # ones without changing the two endpoints of the remaining path.
    states = range(2)
    edges = list(product(states, repeat=2))
    cases = 0
    for mask in range(16):
        # A is the relation of all possible moves on (empty, 1).
        a = {edge for bit, edge in enumerate(edges) if mask >> bit & 1}
        powers = [{(0, 0), (1, 1)}]
        for _ in range(5):
            powers.append(compose(powers[-1], a))
        assert powers[5] <= powers[3]  # No input left.
        for edge in edges:
            for simultaneous in (0, 1):
                # Fix the one move reading the remaining input bit.
                # Its position among the output-only moves may change.
                def paths(n):
                    result = set()
                    for j in range(n - simultaneous + 1):
                        before = compose(powers[j], {edge})
                        result |= compose(before, powers[n - simultaneous - j])
                    return result

                assert paths(5) <= paths(3)
                cases += 1
    print(" -> ".join(map(str, orbit)))
    print(f"{x:b} -> {y:b}")
    print(f"Checked 16 output-only relations and {cases} one-input cases.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    check()
