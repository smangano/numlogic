"""Independent checks for the review of the seven-test comparison design (PR 77, 4097912).

Shares no code with experiments/SmallMachineComparison.py.  Ticks come from claude/machines/show.py.
Standard library only.

    python3 -B claude/review/checks/comparison_battery_review.py            # widths 8, 10, 12: about 1 min
    python3 -B claude/review/checks/comparison_battery_review.py pair 14 16 # the pair at larger widths, 35 s
    python3 -B claude/review/checks/comparison_battery_review.py profile 8 10 12 14 16   # matched group sizes, 40 s
    python3 -B claude/review/checks/comparison_battery_review.py blur 10 12              # blurred output control, 3 s

For a width n and the cube of all x < 2^n:
    y = F^n(x),  z = F^(n+1)(x + 2^n),  D = number of distinct y,  R = number of distinct (y, z),
    m_y = seeds with output y,  s_y = distinct z in that group.
"""
import math
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "machines"))
from show import dec, step

def scanner(code):
    table = dec(code, 3)
    return lambda x: step(table, 3, x)

MACHINES = {
    "3x+1": lambda x: x // 2 if x % 2 == 0 else (3 * x + 1) // 2,
    "3x-1": lambda x: x // 2 if x % 2 == 0 else (3 * x - 1) // 2,
}
for code in (29127, 29132, 315, 23649, 14247, 13814):
    MACHINES[str(code)] = scanner(code)


def structure(F, n):
    M = 1 << n
    ys, zs = [], []
    for x in range(M):
        y = x
        for _ in range(n):
            y = F(y)
        z = x + M
        for _ in range(n + 1):
            z = F(z)
        ys.append(y)
        zs.append(z)
    groups = defaultdict(list)
    for y, z in zip(ys, zs):
        groups[y].append(z)
    m = {y: len(v) for y, v in groups.items()}
    s = {y: len(set(v)) for y, v in groups.items()}
    D, R = len(groups), sum(s.values())
    multi = [y for y in groups if m[y] > 1]
    biggest = min((y for y in groups if m[y] == max(m.values())))
    rest = [y for y in groups if y != biggest]
    # conditional entropy of z given y, one vote per seed
    h = 0.0
    for y, v in groups.items():
        for c in Counter(v).values():
            h -= c / M * math.log2(c / len(v))
    return {
        "D": D, "R": R, "M": M,
        "R/D": R / D,
        "multi": (sum(s[y] for y in multi) / len(multi)) if multi else None,
        "rest": (sum(s[y] for y in rest) / len(rest)) if rest else None,
        "room": (R - D) / (M - D) if M > D else None,
        "H(z|y)": h,
        "largest": (m[biggest], s[biggest]),
        "singletons": sum(1 for y in groups if m[y] == 1),
    }


def profile(F, n):
    """Mean number of distinct high-one answers for groups of similar size, and the entropies."""
    M = 1 << n
    groups = defaultdict(list)
    for x in range(M):
        y = x
        for _ in range(n):
            y = F(y)
        z = x + M
        for _ in range(n + 1):
            z = F(z)
        groups[y].append(z)
    bins = defaultdict(list)
    for v in groups.values():
        bins[len(v).bit_length()].append(len(set(v)))
    hy = -sum(len(v) / M * math.log2(len(v) / M) for v in groups.values())
    zc = Counter(z for v in groups.values() for z in v)
    hz = -sum(c / M * math.log2(c / M) for c in zc.values())
    hyz = 0.0
    for v in groups.values():
        for c in Counter(v).values():
            hyz -= c / M * math.log2(c / M)
    return bins, hy, hz, hyz


def entry_times(F, n, cap):
    """First tick at which the orbit is on its cycle, or None if no repeat is seen within cap ticks."""
    out = []
    for x in range(1 << n):
        seen = {}
        y, t = x, 0
        while y not in seen and t <= cap:
            seen[y] = t
            y = F(y)
            t += 1
        out.append(seen[y] if y in seen else None)
    return out


def fmt(v):
    return "   n/a" if v is None else f"{v:6.3f}"


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "blur":
        print("Control with a known answer: the same machine, read through a poorer current output (low bits of y dropped).")
        for name in ("13814", "14247", "315"):
            for n in [int(a) for a in sys.argv[2:]]:
                F, M = MACHINES[name], 1 << n
                pairs = []
                for x in range(M):
                    y = x
                    for _ in range(n):
                        y = F(y)
                    z = x + M
                    for _ in range(n + 1):
                        z = F(z)
                    pairs.append((y, z))
                row = []
                for k in range(4):
                    g = defaultdict(set)
                    for y, z in pairs:
                        g[y >> k].add(z)
                    row.append(f"{k} bits dropped: R/D = {sum(len(v) for v in g.values())}/{len(g)} = {sum(len(v) for v in g.values()) / len(g):.3f}")
                print(f"{name:>6} n={n}: " + "   ".join(row))
        return
    if len(sys.argv) > 1 and sys.argv[1] == "profile":
        print("Mean distinct high-one answers per group, by group size m (count of groups in brackets).")
        shared = higher = 0
        for n in [int(a) for a in sys.argv[2:]]:
            both = {}
            for name in ("14247", "13814"):
                bins, hy, hz, hyz = profile(MACHINES[name], n)
                both[name] = bins
                row = "  ".join(f"m<{1 << k}: {sum(v) / len(v):5.2f} [{len(v)}]" for k, v in sorted(bins.items()))
                print(f"n={n} {name}: {row}")
                print(f"        entropies in bits per seed: H(y) = {hy:.3f}, H(z) = {hz:.3f}, H(y,z) = {hyz:.3f}, H(z|y) = {hyz - hy:.3f}, I(y;z) = {hy + hz - hyz:.3f}")
            for k in both["14247"]:
                if k > 1 and k in both["13814"]:          # size classes with m >= 2 that both machines populate
                    shared += 1
                    a, b = both["14247"][k], both["13814"][k]
                    higher += sum(b) * len(a) > sum(a) * len(b)
        print(f"13814 has the larger mean in {higher} of the {shared} size classes (m >= 2) that both machines populate")
        return
    if len(sys.argv) > 1 and sys.argv[1] == "pair":
        widths = [int(a) for a in sys.argv[2:]]
        names = ["14247", "13814"]
    else:
        widths = [8, 10, 12]
        names = list(MACHINES)
    print("Test 6.  R/D is the proposed sort key; 'multi' keeps groups with m>1; 'rest' drops the largest group;")
    print("         'room' = (R-D)/(M-D), the share of possible splits that happen; H(z|y) in bits per seed.")
    print(f"{'machine':>8} {'n':>3} {'D':>6} {'R':>6} {'R/D':>6} {'multi':>6} {'rest':>6} {'room':>6} {'H(z|y)':>6}  largest (m,s)  singletons")
    for name in names:
        for n in widths:
            r = structure(MACHINES[name], n)
            print(f"{name:>8} {n:3d} {r['D']:6d} {r['R']:6d} {fmt(r['R/D'])} {fmt(r['multi'])} {fmt(r['rest'])} {fmt(r['room'])} {fmt(r['H(z|y)'])}  {r['largest']}  {r['singletons']}")
    if len(sys.argv) > 1:
        return
    print()
    print("Share of the cube already on its cycle, and the size of the 'no repeat yet' sample of test 3.")
    print(f"{'machine':>8} {'n':>3} {'on cycle by n':>14} {'by 4n':>8} {'by 8n':>8} {'no repeat seen in 8n':>21} {'late transient pairs / all late pairs (H=4n)':>46}")
    for name in names:
        for n in widths:
            F = MACHINES[name]
            M = 1 << n
            # first repeat tick j = entry + period; computed directly
            first_repeat = []
            entry = []
            for x in range(M):
                seen = {}
                y, t = x, 0
                while y not in seen and t <= 8 * n:
                    seen[y] = t
                    y = F(y)
                    t += 1
                if y in seen:
                    entry.append(seen[y]); first_repeat.append(t)
                else:
                    entry.append(None); first_repeat.append(None)
            on = lambda T: sum(1 for e in entry if e is not None and e <= T) / M
            H = 4 * n
            late = sum(max(0, min(H, (j if j is not None else H + 1)) - n + (0 if (j is not None and j <= H) else 0))
                       for j in first_repeat)
            # pairs (seed, t) with n <= t <= H and no repeat through t-1, i.e. t <= j
            pairs = 0
            for j in first_repeat:
                last = H if j is None else min(H, j)
                if last >= n:
                    pairs += last - n + 1
            total = M * (H - n + 1)
            print(f"{name:>8} {n:3d} {on(n):14.3f} {on(4*n):8.3f} {on(8*n):8.3f} {sum(1 for e in entry if e is None)/M:21.3f} {pairs:>30d} / {total} = {pairs/total:.3f}")


if __name__ == "__main__":
    main()
