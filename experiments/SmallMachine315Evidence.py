"""Finite checks for the local 315 research note. Python 3, no solver needed.

Run python3 -B experiments/SmallMachine315Evidence.py from the repo root.
See notes/315-independent.md for the induction and the unbounded statements.
"""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from show import dec, step

T = dec(315, 3)


def check(ok, what):
    if not ok:
        raise ValueError(what)


@cache
def tick(x):
    """Arithmetic row, independently checked against the scanner below."""
    if x == 0:
        return 0
    u, d = divmod(x, 4)
    if d == 0:
        return 2 * tick(2 * u)
    return 4 * tick(u) + 2 - 2 * (u % 2) + (d == 2)


def cycle_certificate():
    # The lowest eleven input bits determine the lowest ten output bits.
    modulus = 1 << 10
    pairs = [(tick(x) % modulus, tick(x + modulus) % modulus)
             for x in range(modulus)]
    marked = [int(x != 0 and x % 4 == 0) for x in range(modulus)]
    rank = [0] * modulus
    for _ in range(22):
        rank = [marked[x] + max(rank[y] for y in pair) for x, pair in enumerate(pairs)]
    for x, pair in enumerate(pairs):
        for y in pair:
            check(rank[x] >= rank[y] + marked[x], ("rank", x, y))
    check((min(rank), max(rank), sum(rank)) == (0, 10, 2116), "rank totals")
    print("Cycle certificate: 1024 residues, 2048 edges, rank 0..10")


def legal(x, k):
    return "000000000" not in format(x, f"0{k}b")


def speed_certificate():
    # A nonrepeating trajectory cannot visit any of these small inputs.
    for x in range(16):
        y = x
        for _ in range(6):
            y = tick(y)
        check(tick(tick(y)) == y, ("small seed", x))

    k = 12
    M = 1 << k
    vertices = {r for r in range(M) if legal(r, k)}
    edges = {r: set() for r in vertices}
    for u in range(2*M):
        r, v = u % M, tick(u) % M
        if r in vertices and legal(u, k+1) and v in vertices:
            edges[r].add(v)

    # Remove a digit only when its permanent nonzero status is certified.
    risk = {r for r in vertices if r % 4 == 0}
    while True:
        more = {r for r in vertices - risk if edges[r] & risk}
        if not more:
            break
        risk |= more
    safe = vertices - risk
    check((len(vertices), len(risk)) == (4076, 2583), "vertex counts")
    for r in safe:
        check(r % 4 != 0 and edges[r] <= safe, ("unsafe projection", r))

    moves = {r: (1, edges[r]) for r in risk}
    for r in safe:
        children = {r // 4 + d * (M // 4) for d in range(4)} & vertices
        moves[r] = (-6, children)
    price = dict.fromkeys(vertices, 0)
    for _ in range(20):
        price = {r: max([price[r]] + [fee + price[s] for s in targets])
                 for r, (fee, targets) in moves.items()}

    # Check the inequalities directly, independent of how prices were found.
    check((min(price.values()), max(price.values()), sum(price.values())) ==
          (0, 11, 9826), "price totals")
    for r in risk:
        for u in (r, r+M):
            v = tick(u) % M
            if legal(u, k+1) and v in vertices:
                check(price[r] >= 1 + price[v], ("time", r, v))
    for v in vertices:
        for digit in (1, 2, 3):
            r = (4*v + digit) % M
            if r in safe:
                check(price[r] >= price[v] - 6, ("projection", r, v))
    print("Speed certificate: 4076 vertices, 1493 safe, price 0..11")


def raw(s, q):
    """Scan a fixed-length block, preserving high zeros and the first bit."""
    x, out = int(s, 4), 0
    for i in range(2*len(s)):
        q, b = T[q, (x >> i) & 1]
        out |= b << i
    digits = "".join(str((out >> (2*i)) & 3) for i in reversed(range(len(s))))
    return q, digits


def target(n, phase):
    return (("3" if phase else "") + "21"*n)[:n]


def moving_word(left, m, right, t):
    n = left + 6*m + right
    i = left - (t+1)//3
    check(t >= 0 and left >= 5 and left % 2 and m >= 1 and right >= 4, "parameters")
    check(i >= 3, "block at boundary")
    base = target(n, t % 2)
    block = ("012", "021", "123")[t % 3]
    return base[:i] + block*(2*m) + base[i+6*m:]


def block_checks():
    for d in "123":
        check(raw(d, 0)[0] == 0, "nonzero suffix")
    for word, q, q1, out in (
            ("12", 0, 0, "03"), ("12", 1, 0, "02"),
            ("21", 0, 0, "30"), ("21", 1, 0, "23"),
            ("012", 0, 1, "103"), ("012", 1, 1, "102"),
            ("021", 0, 1, "130"), ("021", 1, 1, "123"),
            ("123", 0, 0, "030")):
        check(raw(word, q) == (q1, out), ("raw", word, q))
    # Diagnostics only. The general identity follows from the raw rows.
    for left, m, right in ((7, 1, 4), (13, 2, 5), (35, 7, 4)):
        for t in range(3*(left-3)+1):
            s = moving_word(left, m, right, t)
            x = int(s, 4)
            check(step(T, 3, x) == int(moving_word(left, m, right, t+1), 4),
                  ("position", left, m, right, t))
            D = int(s[0] not in "23") + sum(s[i:i+2] not in ("21","12","32")
                                           for i in range(len(s)-1))
            H = min(sum(u != v for u, v in zip(s, target(len(s), p))) for p in (0, 1))
            Z = max(map(len, bin(x)[2:].split("1")))
            check(D == H == 4*m and Z == (4, 2, 2)[t % 3], ("scores", s))
    print("Moving block: nine raw rows and three sample trajectories checked")


def absorption_checks():
    # High digits first. Each row represents U V^k C for every k >= 0.
    # The two loop checks make its image affine in 64^k, so two
    # evaluations per edge suffice. See notes/315-independent.md.
    rows = [
        ("21", "201", "2012"),
        ("3", "210", "21021"),
        ("21", "123", "1232"),
        ("3", "201", "20121"),
        ("210", "210", "212"),
        ("3", "123", "12321"),
        ("20", "120", "1212"),
        ("30", "210", "2121"),
        ("1023", "123", "212"),
        ("123", "201", "2121"),
        ("21", "210", "21212"),
        ("321", "123", "2121"),
        ("21", "201", "21212"),
    ]
    for t, (u, v, c) in enumerate(rows):
        check(len(v) == 3 and c and raw(c, 0)[0] == raw(v, 0)[0] == 0,
              ("loop", t))
        check(int(c[-1]) % 2 == t % 2, ("suffix parity", t))
    for k in (0, 1):
        words = [u + v*k + c for u, v, c in rows]
        check(words[0] == "212" + "012"*(k+1), "initial block")
        check(words[-1] == "212" + "012"*k + "1212", "absorbed block")
        xs = [int(word, 4) for word in words]
        for t, x in enumerate(xs):
            gain = int(t >= 8) + int(t >= 10)
            check(x.bit_length() == 12 + 6*k + gain, ("width", k, t))
            if t < 12:
                check(step(T, 3, x) == tick(x) == xs[t+1], ("edge", k, t))
    print("Absorption: 12 edges, scanner loops and two evaluations per edge checked")


def absorption_examples():
    # Regression tests only. Include the original 24 examples, odd numbers
    # of triples at the boundary, and both parities of the suffix length.
    count = 0
    for left in (3, 5, 9, 25):
        triples = (1, 2, 3, 4, 6, 9, 16, 31) if left == 3 else (2, 4, 6, 16)
        suffixes = (0, 1, 2, 3, 4, 7, 12) if left == 3 else (4, 7)
        for h in triples:
            for r in suffixes:
                if left == 3:
                    word = "212" + "012"*h + ("12"*r)[:r]
                else:
                    word = moving_word(left, h//2, r, 0)
                x = int(word, 4)
                width = x.bit_length()
                arrival = 3*(left-3)
                entry = arrival + 12*h - 2
                y = step(T, 3, x)
                for t in range(entry+1):
                    if t >= arrival and (t-arrival) % 12 in (8, 10):
                        width += 1
                    z = step(T, 3, y)
                    check(x.bit_length() == width, ("growth", left, h, r, t))
                    check((x == z) == (t == entry), ("entry", left, h, r, t))
                    x, y = y, z
                count += 1
    print(f"Absorption: width and first cycle entry verified on {count} trajectories")


if __name__ == "__main__":
    for x in range(8192):
        check(tick(x) == step(T, 3, x), ("arithmetic", x))
    cycle_certificate()
    speed_certificate()
    block_checks()
    absorption_checks()
    absorption_examples()
