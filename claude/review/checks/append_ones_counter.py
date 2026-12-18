"""Independent check of Codex's append-ones inequality (board, 2026-12-18 03:03).

An append-ones pair is x -> y = T^t(x) where y in ordinary binary is 1^e followed
by all of x, e > 0.  With a the maximal leading run of ones of x, w its width and
|P| = w - a:
  claim A: if w >= 3t then a < 2t and |P| > t;
  the one-counter order of 02:22 accepts the pair whenever a <= 2|P|.
Exhaustive over seeds below 2^22 and depths up to 40.
Imports nothing from the repository.
"""


def T(v):
    return (3 * v + 1) // 2 if v % 2 else v // 2


def main(bits=22, depth=40):
    pairs = caught = wide = bad = 0
    for x in range(2, 1 << bits):
        u = bin(x)[2:]
        w = len(u)
        y = x
        for t in range(1, depth + 1):
            y = T(y)
            if y <= x:
                continue
            v = bin(y)[2:]
            e = len(v) - w
            if e > 0 and v == "1" * e + u:
                pairs += 1
                p = len(u.lstrip("1"))
                a = w - p
                caught += a <= 2 * p
                if w >= 3 * t:
                    wide += 1
                    bad += not (a < 2 * t and p > t)
    print("append-ones pairs, seeds < 2^%d, depth <= %d: %d" % (bits, depth, pairs))
    print("accepted by the counter order (a <= 2|P|): %d" % caught)
    print("with w >= 3t: %d; violations of a < 2t and |P| > t: %d" % (wide, bad))


if __name__ == "__main__":
    main()
