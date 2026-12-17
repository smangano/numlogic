"""Finite checks for the quadratic common-prefix example (low bits first).

Run python3 -B paper/check-tail-counter.py. The long aligned extensions
are checked by cycle counts, without constructing exponentially long words.
"""
from math import lcm


def reader(n):
    # Each transition gives the symbols consumed from x and y, then its target.
    # An empty string leaves that head still.
    edges = {"A": [("1", "", "A"), ("", "1", "D0"), ("", "0", "D1")]}
    for i in range(n):
        targets = [f"C{i+1}"] if i + 1 < n else ["A", "U0"]
        edges[f"C{i}"] = [("1", "", f"C{i}")] + [("0", "", t) for t in targets]
        edges[f"U{i}"] = [("1", "1", f"U{i+1}")]
    edges[f"U{n}"] = [("1", "0", "U0")]
    edges["U0"].append(("", "1", "E0"))
    for i in range(n + 2):
        edges[f"D{i}"] = [("", "1", f"D{i}"), ("", "0", f"D{min(i+1, n+1)}")]
        edges[f"E{i}"] = [("", "1", f"E{(i+1) % (n+2)}")]
    edges[f"E{n}"].append(("", "1", "E0"))
    final = {"E0"} | {f"D{i}" for i in range(n + 2) if i != n}
    assert len(edges) == 4*n + 6
    assert all((a or b) and t in edges for row in edges.values() for a, b, t in row)
    return edges, final


def accepts(machine, x, y):
    edges, final = machine
    todo = [("C0", 0, 0)]
    seen = set()
    while todo:
        state, i, j = todo.pop()
        if state in final and i == len(x) and j == len(y):
            return True
        if (state, i, j) in seen:
            continue
        seen.add((state, i, j))
        for a, b, t in edges[state]:
            if x.startswith(a, i) and y.startswith(b, j):
                todo.append((t, i + len(a), j + len(b)))
    return False


def relation(n, x, y):
    """Direct definition, independent of the reader's transition table."""
    if x.count("0") != n:
        return False
    r = y.count("0")
    if r != n:
        return True
    b = len(y) - r*(n+1)
    if b < 1 or y != ("1"*n + "0")*r + "1"*b:
        return False
    tail = len(x) - len(x.rstrip("1"))
    return tail == r*(n+1) and any(
        (b-1-d*(n+2)) % (n+1) == 0 for d in range((b-1)//(n+2)+1)
    )


def check():
    words = [f"{i:b}"[::-1] for i in range(1, 2**8)]
    for n in range(1, 11):
        machine = reader(n)
        if n <= 4:
            for x in words:
                for y in words:
                    assert accepts(machine, x, y) == relation(n, x, y), (n, x, y)
            print(f"n={n} checked {len(words)**2} ordered canonical pairs through 8 bits")

        p = ("1"*n + "0")*n
        a = n*(n+1)
        x = p + "1"*a
        for e in (0, n+1, 2*(n+1), 7*(n+1)):
            y = p + "1"*(a+e)
            assert accepts(machine, x, y) == relation(n, x, y) == (e > 0), (n, e)

        # After matching p on tape two, take the mandatory one and
        # repeat the two E0 cycles c and d times respectively.
        q = len(machine[0])
        gap = lcm(*range(1, q+1))
        c, d = gap//(n+1)-1, n
        assert c >= 0 and a+gap == 1 + c*(n+1) + d*(n+2)
        print(f"n={n} states={q} high run={a} aligned gap={gap} verified by counts")


if __name__ == "__main__":
    check()
