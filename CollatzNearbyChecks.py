"""Reproduce the finite checks in the note on nearby arithmetic tables.

All computations are over integers. No Lean theorem depends on this file.
Run with python3 CollatzNearbyChecks.py.
"""


def shortcut(n):
    return (3*n + 1)//2 if n % 2 else n//2


def neighbor(n):
    return shortcut(n) + (2 if n % 4 == 3 else 0)


def first_drop(n, limit):
    x = n
    for t in range(1, limit + 1):
        x = neighbor(x)
        if x < n:
            return t
    raise RuntimeError(f"No drop from {n} through step {limit}")


def first_return(n, limit):
    x = n
    odds = 0
    for t in range(1, limit + 1):
        odds += x % 2
        x = shortcut(x)
        if 13*odds <= 7*t:
            return t
    raise RuntimeError(f"No 7/13 return from {n} through step {limit}")


def truncated(n, w):
    if not n % 2:
        return n//2
    q = 1 << w
    a = y = n % q
    for _ in range(w):
        y = shortcut(y)
        if y < a:
            return shortcut(n)
    return n//2 + (n + 1) % q


def main():
    limit = 1_000_000
    m = 400
    w = 13*m
    if not 2*limit*7883**m < 8192**m:
        raise AssertionError("Insufficient room for the extra rows")
    drop = ret = (0, 0)
    for n in range(1, limit + 1):
        t = first_return(n, w)
        if t > ret[0]:
            ret = t, n
        if n > 1:
            t = first_drop(n, w)
            if t > drop[0]:
                drop = t, n
    print(f"Checked all starts 1 through {limit:,}.")
    print(f"Longest first 7/13 return under T was {ret[0]} at {ret[1]}.")
    print(f"Longest first drop under G for n > 1 was {drop[0]} at {drop[1]}.")
    for k in range(6):
        w = 21*k + 10
        b, rem = divmod(1 << w, 49)
        cycle = [32*b + 27, 48*b + 41, 72*b + 62, 36*b + 31, 54*b + 47]
        if rem != 44 or [truncated(n, w) for n in cycle] != cycle[1:] + cycle[:1]:
            raise AssertionError(f"Five-cycle failed for width {w}")
        print(f"Width {w} has the predicted five-cycle starting at {cycle[0]}.")


if __name__ == "__main__":
    main()
