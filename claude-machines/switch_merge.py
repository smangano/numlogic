"""Necessary width classes for a 00 / 01 meeting after shared 01 pairs.

The two histories may start at different vertices and use different controls.
See paper/switch-merge.md. The class enumeration uses exact integer arithmetic.
"""

import argparse

DIGITS = (-1, 0, 3)


def width_classes(depth):
    """At index j >= 2, return allowed Q^{-1} mod 3^(j-1) for even widths."""
    classes = [set() for _ in range(depth+1)]
    divisor = [3**j for j in range(depth+1)]
    inv = [0] + [pow(2 * 4**j, -1, 3**(j-1)) for j in range(1, depth+1)]

    def visit(j, a, b, la, ha, lb, hb):
        # J + epsilon lies in [la,ha), J lies in [lb,hb).
        # Integer endpoints and 0 < epsilon < 1 make this test exact.
        if la >= ha or lb >= hb or la > hb or lb >= ha:
            return
        d = divisor[j]
        if j:
            # (a-b)*Q = 6*4^j mod 3^j. For even widths Q = 1 mod 3.
            if (a-b-6*4**j) % min(d, 9):
                return
            if j >= 2:
                classes[j].add(((a-b)//3 * inv[j]) % (d//3))
        if j == depth:
            return
        for da in DIGITS:
            aa = 4*a+d*da
            left = max(4*la, aa)
            right = min(4*ha, aa+3*d)
            if left >= right:
                continue
            for db in DIGITS:
                bb = 4*b+3*d*db
                visit(j+1, aa, bb, left, right,
                      max(4*lb, bb), min(4*hb, bb+9*d))

    for a in (0, 1):
        for b in (0, -1):
            visit(0, a, b, a, a+1, b, b+3)
    return classes


def endpoints(k, shared):
    """Independent small-width check by actual pair iteration."""
    modulus = 2**k

    def pair(x, wire):
        # Call only on even first inputs.
        m = x//2 + wire*(modulus//2)
        return ((3*m+1)//2 if m % 2 else m//2) % modulus

    def step(xs, q):
        return {pair(x, wire) for x in xs if x % 4 == 2*q for wire in (0, 1)}

    xs = range(0, modulus, 2)
    for _ in range(shared):
        xs = step(xs, 1)
    return step(xs, 0) & step(xs, 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=11)
    depth = parser.parse_args().depth
    if depth < 4:
        parser.error("choose at least four shared pairs")
    classes = width_classes(depth)
    for j in range(2, depth+1):
        n = 3**(j-2)
        print(f"j={j:2} possible={len(classes[j]):5} of {n:5} even classes mod {2*n}")
    excluded = [2*r for r in range(9) if pow(4, -r, 27) not in classes[4]]
    if excluded != [12]:
        raise ValueError(("wrong excluded widths mod 18", excluded))
    if endpoints(12, 4) or 20 not in endpoints(16, 4):
        raise ValueError("direct pair check failed")
    print("Four pairs exclude k = 12 mod 18. Direct k=12 and k=16 checks passed.")


if __name__ == "__main__":
    main()
