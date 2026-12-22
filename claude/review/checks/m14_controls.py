"""Independent check of the four M14 packets (PR 44) with the scanner in
claude/machines/show.py, and the M14 binary search on the 12 open machines.

  python3 -B claude/review/checks/m14_controls.py PATH/orbit-evolution-lab
"""
import json, sys
sys.path.insert(0, "claude/machines")
from show import dec, step

LAB = sys.argv[1]
N = 1 << 18


def reader(nxt, out, x, start=0):
    """Run a binary reader low bit first; return (value of emitted word, final state)."""
    q, v, i = start, 0, 0
    while x:
        b = x & 1; x >>= 1
        v |= out[2*q + b] << i; q = nxt[2*q + b]; i += 1
    return v, q


def controls():
    for m in (14252, 9450, 23649, 315):
        c = json.load(open(f"{LAB}/examples/m14/{m}.json"))["candidate"]
        a = c["args"]; T = dec(m, 3)
        assert [list(T[q, b]) for q in range(3) for b in range(2)] == c["rows"], m
        F = lambda x: step(T, 3, x)
        if c["method"] == "binary":
            nxt = [r[0] for r in a["rank"]]; out = [r[1] for r in a["rank"]]
            R = lambda x: reader(nxt, out, x)[0]
            d, p = a["delay"], a["period"]
            bad = ret = 0
            for x in range(N):
                o = [x]
                for _ in range(d + p): o.append(F(o[-1]))
                if o[d] == o[d + p]: ret += 1
                elif not R(o[1]) < R(o[0]): bad += 1
            print(m, "binary, delay", d, "period", p, "| inputs below 2^18 that neither return nor descend:", bad,
                  "| returns:", ret)
        else:
            g = a["gap"]; pay, end = a["pay"], a["end"]; nxt = a["next"]

            def P(x):
                q, s = 0, 0
                while x:
                    b = x & 1; x >>= 1
                    s += pay[2*q + b]; q = nxt[2*q + b]
                return s + end[q]
            rise = short = 0
            for x in range(N):
                y = x
                for _ in range(g): y = F(y)
                if P(y) > P(x): rise += 1
                if P(x) < x.bit_length(): short += 1
            print(m, "priced, gap", g, "pay", pay, "end", end, "| price rises:", rise, "| price below width:", short,
                  "| least pay", min(pay))


def open_machines():
    sys.path.insert(0, LAB)
    from oel import rank_search
    for m in (1494, 13814, 13815, 14031, 14247, 40338, 40374, 1611, 11286, 20358, 23643, 28724):
        rows = [list(divmod(m // 6**i % 6, 2)) for i in range(6)]
        packet, stats = rank_search.search(rows)
        print(m, "proof" if packet else "none", stats, flush=True)


if __name__ == "__main__":
    controls()
    open_machines()
