"""Check the block diagnostic with integers and scanner states only. No SAT."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from show import dec, step

# Hand-designed control. State order A, B, C, P, Q. Entries (next, output).
CONTROL = {(q, b): pair for q, row in enumerate([
    [(0, 0), (1, 0)], [(2, 0), (3, 0)], [(2, 0), (2, 1)],
    [(4, 0), (4, 1)], [(2, 1), (3, 1)]
]) for b, pair in enumerate(row)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def direct_probes(table, d):
    """V fixes U and Z. Test the three implications using full integers."""
    def run(n):
        for _ in range(d):
            n = step(table, len(table) // 2, n)
        return n

    base = 1 << d
    sets = [[], [], []]
    for x in range(base**2 // 2, base**2):
        h, low = divmod(run(x), base)
        if not h:
            continue
        sets[0].append(x)
        pair = low + base*x + base**3*h
        if run((1 + base**2)*x) != pair:
            continue
        sets[1].append(x)
        if run(pair) == (1 + base)*low + base**2*(1 + (1 << h.bit_length()))*h:
            sets[2].append(x)
    return sets


def verify_weight(table):
    """Prefix input ones minus raw output ones is the current state's weight."""
    weight = (0, 1, 1, 2, 2)
    for (q, b), (r, out) in table.items():
        require(weight[r] - weight[q] == b - out, "Weight identity")
        require(q != 0 or out == 0, "Discarded output must be zero")
        require((r != 0) == (q != 0 or b == 1), "Seen-one flag")
    for q in range(1, len(weight)):
        seen = set()
        while q not in seen:
            seen.add(q)
            q = table[q, 0][0]
        require(weight[q] == 1, "Final weight")


def check_loops(table, u, v, y, z):
    """Check the finite premises of both transfers for arbitrary exponents."""
    require(all(w and set(w) <= set("01") for w in (u, v, y, z)), "Binary blocks")
    require(len(u) == 1 and len(v) == 2 and len(y) == len(z), "Block lengths")
    require(v[-1] == z[-1] == "1", "Canonical high bit")

    def read(q, word, expected):
        out = ""
        for bit in word:
            q, emitted = table[q, int(bit)]
            out += str(emitted)
        require(out == expected, f"On {word} got {out}, expected {expected}")
        return q

    def tail(q, word):
        q = read(q, "0"*len(word), word)
        seen = set()
        while q not in seen:
            seen.add(q)
            q = read(q, "0", "0")

    require(read(0, u, u) == 0, "U loop")
    p = read(0, v, u*2)
    require(read(p, v, v) == read(p, z, z) == p, "V and Z copy loops")
    tail(p, z)
    require(read(0, y, y) == 0, "Y loop")
    q = read(0, z, y)
    r = read(q, z, z)
    require(read(r, z, z) == r, "Z copy loop")
    tail(r, "")


if __name__ == "__main__":
    for code, d, counts in [(13815, 3, [31, 0, 0]), (40374, 2, [6, 1, 0])]:
        sets = direct_probes(dec(code, 3), d)
        require(list(map(len, sets)) == counts, "Unexpected survivor counts")
        print(code, counts)
    verify_weight(CONTROL)
    check_loops(CONTROL, "0", "11", "00", "01")
    print("Verified control weight, both transfers and infinite zero tails")
