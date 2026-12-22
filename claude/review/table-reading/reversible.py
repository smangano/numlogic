"""One-to-one check for the 19 open scanners (all inputs), and growth runs.

Run from the repository root:  python3 -B claude/review/table-reading/reversible.py
The product walks pairs of scanner states on two inputs that have already
differed and asks whether all retained emissions can agree, flush included.
"""
ROWS = {
    1611: [(1, 1), (2, 0), (1, 0), (0, 1), (0, 1), (0, 0)],
    315: [(1, 1), (2, 0), (1, 0), (0, 1), (0, 0), (0, 0)],
    9450: [(0, 0), (1, 1), (2, 0), (0, 1), (0, 1), (0, 1)],
    13820: [(1, 0), (2, 1), (2, 1), (1, 1), (2, 0), (0, 1)],
    11286: [(0, 0), (1, 1), (0, 1), (2, 0), (1, 0), (0, 1)],
    23649: [(1, 1), (2, 1), (1, 0), (0, 1), (0, 0), (1, 1)],
    20358: [(0, 0), (1, 1), (0, 1), (2, 0), (1, 1), (1, 0)],
    14252: [(1, 0), (2, 1), (2, 1), (2, 1), (2, 0), (0, 1)],
    40338: [(0, 0), (1, 1), (2, 0), (0, 0), (0, 1), (2, 1)],
    14031: [(1, 1), (2, 0), (2, 1), (2, 0), (2, 0), (0, 1)],
    40554: [(0, 0), (1, 1), (2, 0), (0, 1), (0, 1), (2, 1)],
    23643: [(1, 1), (2, 0), (1, 0), (0, 1), (0, 0), (1, 1)],
    1494: [(0, 0), (1, 1), (2, 1), (0, 0), (0, 1), (0, 0)],
    13815: [(1, 1), (2, 0), (2, 1), (1, 1), (2, 0), (0, 1)],
    13814: [(1, 0), (2, 0), (2, 1), (1, 1), (2, 0), (0, 1)],
    28724: [(1, 0), (2, 1), (2, 1), (0, 0), (2, 0), (1, 1)],
    10134: [(0, 0), (1, 1), (2, 1), (2, 0), (0, 1), (0, 1)],
    40374: [(0, 0), (1, 1), (2, 1), (0, 0), (0, 1), (2, 1)],
    14247: [(1, 1), (2, 0), (2, 1), (2, 1), (2, 0), (0, 1)],
}


def tick(r, x):
    q = v = 0
    for i in range(x.bit_length() + 2):
        q, o = r[2*q + ((x >> i) & 1)]
        if i and o:
            v |= 1 << (i-1)
    return v


def injective(r):
    # states: (q1,q2,diff,first)
    start=(0,0,0,1); seen={start}; st=[start]
    while st:
        q1,q2,d,f=st.pop()
        if d:
            # try ending here: both read zeros twice, emissions must agree (first emission discarded if f)
            a,b=q1,q2; ok=True; ff=f
            for _ in range(2):
                a,o1=r[2*a]; b,o2=r[2*b]
                if not ff and o1!=o2: ok=False
                ff=0
            if ok: return False
        for b1 in (0,1):
            for b2 in (0,1):
                n1,o1=r[2*q1+b1]; n2,o2=r[2*q2+b2]
                if not f and o1!=o2: continue
                s=(n1,n2,d or b1!=b2,0)
                if s not in seen: seen.add(s); st.append(s)
    return True

if __name__ == "__main__":
    for m, r in ROWS.items():
        seen = set()
        hits = 0
        for x in range(1 << 14):
            y = tick(r, x)
            hits += y in seen
            seen.add(y)
        print(m, "one-to-one on all inputs:", injective(r),
              "| collisions below 2^14:", hits)
    for m, x in ((11286, 11), (23643, 4), (28724, 2), (1611, 4), (20358, 10)):
        start = x
        back = False
        for t in range(3000):
            x = tick(ROWS[m], x)
            back = back or x == start
        print(m, "start", start, "width after 3000 ticks:", x.bit_length(),
              "| returned to start:", back)
