"""Can the upper and lower parts of a 22-tick image be used independently?

Run python3 -B experiments/SmallMachine14247Split.py from the repository root.
At width n = 22 + d, split immediately above the low d bits. Use only
parts of genuine images. Stop at the first late combination or width 32.
"""
from SmallMachine14247Images import CYCLE, Images, TABLE, step


def run(x, t):
    for _ in range(t):
        x = step(TABLE, 3, x)
    return x


def image(g, top, free):
    """F^22 on {top * 2^free + i | 0 <= i < 2^free}."""
    s = 1
    for b in (bin(top)[2:] if top else ""):
        s = g.node(s, 0) if b == "0" else g.node(0, s)
    for _ in range(free):
        s = g.node(s, s)
    for _ in range(22):
        s = g.tick(s)
    return s


def source(g, n, value):
    """Recover a genuine witness by fixing the input bits from the top."""
    # Prefer a full-width witness, so padding cannot explain the failure.
    top = int(value in g.words(image(g, 1, n-1)))
    for free in reversed(range(n - 1)):
        top *= 2
        if value not in g.words(image(g, top, free)):
            top += 1
    if run(top, 22) != value:
        raise ValueError("incorrect input witness")
    return top


def main():
    for n in range(23, 33):
        g = Images()
        block = 1 << (n - 22)
        remaining = 2*n + 3 - 22
        actual = sorted(g.words(image(g, 0, n)))
        high, low = {}, {}
        for y in actual:
            high.setdefault(y // block, y)
            low.setdefault(y % block, y)
            if run(y, remaining) not in CYCLE:
                raise ValueError(f"real deadline failure at width {n}: {source(g, n, y)}")
        print(n, "bits:", len(actual), "actual images,", len(high), "upper parts,",
              len(low), "lower parts,", len(high)*len(low), "combinations", flush=True)
        for h, a in high.items():
            for l, b in low.items():
                mixed = h*block + l
                final = run(mixed, remaining)
                if final not in CYCLE:
                    print("upper from", source(g, n, a), "->", a)
                    print("lower from", source(g, n, b), "->", b)
                    print("mixed", mixed, "after", remaining, "more ticks:", final)
                    return
    print("No obstruction through width 32. No conclusion for larger widths.")


if __name__ == "__main__":
    main()
