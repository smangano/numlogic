"""Independent scalar comparison for switch_two_state.cpp compiled with CHECK_PREFIX."""
from itertools import product
from pathlib import Path
import sys

S = 9
D = 3**S
SWAP, SELF, ZERO, ONE = (1, 0), (0, 1), (0, 0), (1, 1)
SHAPES = [(SWAP,SWAP), (SWAP,SELF), (SELF,SWAP), (ZERO,SWAP), (SWAP,ZERO), (ZERO,ONE),
          (SWAP,SWAP), (SWAP,SWAP), (ZERO,SWAP), (ZERO,SWAP), (SWAP,ZERO), (SWAP,ZERO)]


def tick(x):
    return (3*x+1)//2 if x%2 else x//2


def twice(x):
    return tick(tick(x))


def starts(odd, active_a=True, active_b=True):
    # H, A lookahead, B lookahead, remaining count, and two powers of three.
    for H in range(1, (2 if odd else 4)*D+7):
        if H%3 != 2:
            continue
        if odd:
            if H <= D//3+6:
                v, delta = H, D
            elif H >= 17*D//9-1:
                v, delta = H-4*D//3, -D
            else:
                continue
            if not H%2 or twice(H+delta)%2:
                continue
            A = D*3**(tick(H+delta)%2)
            z = twice(H+delta)-A//9
            u = v+(twice(v)%2)*(4*delta//9)
            if (not active_a or z%4 == 3) and (not active_b or u%4 == 3):
                yield (H, twice(z)*active_a, twice(u)*active_b,
                       S-2, A*active_a, D*active_b)
        elif H%2 == 0 and H <= 4*D+5:
            x = twice(H)
            if active_b and tick(H)%2 != 1:
                continue
            if (H <= 4*D//3+5 if x%2 else H >= 32*D//9-2):
                A = D*3**(tick(H)%2)
                v = x+(x%2)*A
                if twice(v)%2==0 and (not active_a or tick(v)%2==1):
                    yield H, x*active_a, H*active_b, S, A*active_a, D*active_b


def even_step(i, state, q, qa, qb):
    H, x, y, left, A, B = state
    p = int(i==1)
    a = -1 if p else x%2
    b = (twice(y)%2) ^ int(i==0)
    if p and H > 4*D//3+5:
        b = -b
    z, u = x+a*A//3**p, y+4*b*B//3**p
    if A and (z<1 or z%2!=p or tick(z)%2!=qa):
        return
    if B and (u<1 or u%2!=p or tick(u)%2!=qb):
        return
    A = A*3**qa//3**q
    B = B*3**qb//3**q
    for w, v in product(range(q+1 if A else 1), range(q+1 if B else 1)):
        xn, yn = twice(z)-w*A, twice(u)-4*v*B
        if (not A or 1<=xn<=A+5) and (not B or 1<=yn<=4*B+5):
            yield H, xn, yn, left-p-q, A, B


def signs(h, threshold, wire, p):
    if not p or not wire:
        yield wire
        return
    if h <= threshold:
        yield 1
    if h >= threshold:
        yield -1


def odd_step(i, state, p, pa, pb):
    H, x, y, left, A, B = state
    for a in signs(x, A//3+2, x%2, p):
        z = x+a*A//3**p
        if A and (z<1 or z%2 or tick(z)%2!=pa):
            continue
        for b in signs(y, 4*B//3+2, twice(y)%2, p):
            u = y+4*b*B//3**p
            if B and (u<1 or u%2 or tick(u)%2!=pb):
                continue
            X,Y = twice(z), twice(u)
            M,N = A*3**pa//3**p, B*3**pb//3**p
            if (not M or 1<=X<=M//2+6) and (not N or 1<=Y<=2*N+6):
                yield H, X, Y, left-p, M,N


def scan(shape, odd):
    a, b = SHAPES[shape]
    step = odd_step if odd else even_step
    active_a = shape<6 or shape%2==0
    active_b = shape<6 or shape%2==1
    def rec(i, l, r):
        if i == 4:
            yield (shape, odd, S, S, *l[:4], *r[:4])
            return
        for q in ([(1,1)] if i==0 else [(0,0),(0,1),(1,0),(1,1)]):
            if tick(l[2])%2 != q[b[0]] or (active_b and tick(r[2])%2 != q[b[1]]):
                continue
            for x in step(i, l, q[0], q[a[0]], q[b[0]]):
                for y in step(i, r, q[1], q[a[1]], q[b[1]]):
                    yield from rec(i+1,x,y)
    for l,r in product(starts(odd),starts(odd,active_a,active_b)):
        if odd and active_a and a[0]==a[1] and l[4]!=r[4]:
            continue
        yield from rec(odd,l,r)


def main(path):
    got = sorted(tuple(map(int,line.split())) for line in Path(path).read_text().splitlines())
    expected = []
    for shape in range(len(SHAPES)):
        for odd in range(2):
            rows = list(scan(shape,odd))
            if not rows:
                raise ValueError((shape,odd,'empty prefix test'))
            expected.extend(rows)
    if sorted(expected)!=got:
        raise ValueError((len(expected),len(got), sorted(set(expected)^set(got))[:5]))
    print(len(got), "four-block prefixes agree across both width parities and all twelve shapes")


if __name__ == "__main__":
    main(sys.argv[1])
