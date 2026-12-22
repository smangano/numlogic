"""Independent checker for far.py certificates.  Shares no code with far.py
except the machine decoder, and uses explicit graph search, not SAT.

Usage: check_far.py 'JSON printed by far.py after SAT'
"""
import sys, json
sys.path.insert(0, "../machines")
from show import dec


def check(code, x0, delta, accept, perm):
    T = dec(code, 3)
    n = len(delta)
    def F(x):
        q = y = 0
        for i in range(x.bit_length() + 6):
            q, o = T[q, (x >> i) & 1]
            if i and o:
                y |= 1 << (i - 1)
        return y
    def inL(x, pad=0):
        s = 0
        for i in range(x.bit_length() + pad):
            s = delta[s][(x >> i) & 1]
        return bool(accept[s])
    # high zeros do not matter
    for s in range(n):
        assert accept[delta[s][0]] == accept[s], "padding"
    assert inL(F(x0)) and not inL(x0), "start"
    # closure: explore (scanner state, L-state on x, L-state on image, started)
    seen = set()
    todo = [(0, 0, 0, False)]
    while todo:
        k = todo.pop()
        if k in seen:
            continue
        seen.add(k)
        q, s, t, started = k
        if accept[s]:                       # x could end here: flush with zeros
            qq, tt, st = q, t, started
            for _ in range(8):
                qq, o = T[qq, 0]
                if st:
                    tt = delta[tt][o]
                st = True
            assert accept[tt], ("closure", k)
        for b in (0, 1):
            q2, o = T[q, b]
            todo.append((q2, delta[s][b], delta[t][o] if started else t, True))
    if perm:
        return True
    # one-to-one on L together with x0.  Each side also tracks whether its
    # word is still a prefix of x0 (m = matched bits, -1 = no).
    w = [(x0 >> i) & 1 for i in range(x0.bit_length())]
    def adv(m, b):
        if m < 0:
            return -1
        if m < len(w):
            return m + 1 if b == w[m] else -1
        return m if b == 0 else -1
    seen = set()
    todo = [(0, 0, 0, 0, 0, 0, False, True)]
    while todo:
        k = todo.pop()
        if k in seen:
            continue
        seen.add(k)
        q1, q2, s1, s2, m1, m2, diff, first = k
        in1 = accept[s1] or m1 == len(w)
        in2 = accept[s2] or m2 == len(w)
        if diff and in1 and in2:            # both could end here; diff implies a bit was read
            a, b, same = q1, q2, True
            for _ in range(8):
                a, o1 = T[a, 0]; b, o2 = T[b, 0]
                same = same and o1 == o2
            assert not same, ("injective", k)
        for b1 in (0, 1):
            for b2 in (0, 1):
                p1, o1 = T[q1, b1]; p2, o2 = T[q2, b2]
                if not first and o1 != o2:
                    continue
                todo.append((p1, p2, delta[s1][b1], delta[s2][b2], adv(m1, b1), adv(m2, b2),
                             diff or b1 != b2, False))
    return True


if __name__ == "__main__":
    j = json.loads(sys.argv[1])
    c = j["cert"]
    print("VALID" if check(j["code"], j["x0"], c["delta"], c["accept"], j["perm"]) else "INVALID")
