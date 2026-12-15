"""Compare CHECK_PREFIX output with scalar lookahead calculations at S_B=12."""

from pathlib import Path
import sys

S = 12
D = 3**S


def tick(x):
    return (3*x + 1)//2 if x % 2 else x//2


def twice(x):
    return tick(tick(x))


def even():
    # Scan every possible B lookahead. No progression arithmetic.
    A, B = 3*D, 4*D
    for H in range(1, B+6):
        if H % 3 != 2 or H % 4 != 2:
            continue
        x, y, rem = twice(H), H, S
        if (H <= B//3+5 if x % 2 else H >= 8*B//9-2):
            for i in range(4):
                p = int(i == 1)
                if p and x % 2:
                    break
                a = -1 if p else x % 2
                b = twice(y) % 2
                if i == 0:
                    b = 1-b
                if p and y > B//3+1:
                    b = -b
                v = x+a*(A//3**p)
                u = y+b*(B//3**p)
                q = tick(v) % 2
                if v % 2 != p or u % 2 != p or tick(u) % 2 != q or (i == 0 and not q):
                    break
                rem -= p+q
                x, y = twice(v), twice(u)
                if q and x > A+2:
                    x -= A
                if q and y > B+2:
                    y -= B
            else:
                yield H, x, y, rem


def odd_step(i, H, x, y, A, rem):
    if i == 4:
        yield H, x, y, rem
        return
    if y % 2:
        return
    p = tick(y) % 2
    a = x % 2
    if p and x > A//3:
        a = -a
    v = x+a*(A//3**p)
    if v % 2 or tick(v) % 2 != p:
        return
    u = twice(y)
    b = u % 2
    if not b or not p or y <= 4*D//3+2:
        yield from odd_step(i+1, H, twice(v), u+b*D, A, rem-p)
    if b and p and y >= 4*D//3+2:
        yield from odd_step(i+1, H, twice(v), u-D, A, rem-p)


def odd():
    for H in range(1, 2*D+7):
        if H % 3 != 2 or H % 4 != 3:
            continue
        if H <= D//3+6:
            v, delta = H, D
        elif H >= 17*D//9-1:
            v, delta = H-4*D//3, -D
        else:
            continue
        if twice(H+delta) % 2:
            continue
        p0 = tick(H+delta) % 2
        A = D*3**p0
        z = twice(H+delta)-A//9
        u = v+(twice(v) % 2)*(4*delta//9)
        if z % 2 and tick(z) % 2 and u % 2 and tick(u) % 2:
            yield from odd_step(1, H, twice(z), twice(u), A, S-2)


if __name__ == "__main__":
    for run, path in zip((even, odd), sys.argv[1:], strict=True):
        expected = sorted(run())
        got = sorted(tuple(map(int, line.split())) for line in Path(path).read_text().splitlines())
        if not expected or got != expected:
            raise ValueError((path, len(expected), len(got), sorted(set(got)^set(expected))[:5]))
        print(run.__name__, len(expected), "prefixes agree")
