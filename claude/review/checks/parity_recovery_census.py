"""Bad-cop check for Codex 21:11 UTC 2026-12-20: what parity recovery says.

The scan discards the first emission. Only rows visited after at least one
input bit must permute. See notes/parity-recovery-review.md for the proof
and the distinction from permutationRows in lean/SmallMachineFamilies.lean.
This script

1. counts parity-recovering tables in every class of the 4,176-table
   three-state census (historical status from p3b.txt, g3.txt, d3.txt)
   and checks the criterion against all four-bit parity records;
2. checks on residues mod 2^k (k <= 12) that the first k parity readings
   are a bijection Z/2^k -> {0,1}^k for the seven retained targets and for a
   census "copy" table whose tick is x -> floor(x/2);
3. reports uniform-sampling benchmarks for selecting six of the 70 open
   growers or two of the 36 rules, distinct from actual proof selection;
4. checks the exact-expansion lemma behind "no pumping certificate for a
   recovering table": if x = y mod 2^m with m >= 1 and x != y, then
   v2(F x - F y) = v2(x - y) - 1 (random pairs, all recovering tables);
5. confirms that none of the 301 table codes in lean/SmallMachinePumpCases.lean
   recovers parity, and counts recovering witnesses of the other methods.

Run: python3 -B claude/review/checks/parity_recovery_census.py   (~5 s)
"""
import random
import re
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
M = ROOT / "claude" / "machines"
sys.path.insert(0, str(M))
from show import dec, step  # noqa: E402

N = 3
RETAINED = [1494, 14031, 1611, 11286, 20358, 23643, 28724]
SLOW = [1611, 11286, 20358, 23643, 28724]
DIV_REMAINING = [1611, 11286, 20358, 23643, 28707, 28724]


def census():
    for code in range(6 ** 6):
        T = dec(code, N)
        nxt = 1
        ok = True
        for q in range(N):
            if q >= nxt:
                ok = False
                break
            for b in range(2):
                t = T[q, b][0]
                if t > nxt:
                    ok = False
                if t == nxt:
                    nxt += 1
            if not ok:
                break
        if not ok or nxt != N:
            continue
        good = True
        for q in range(N):
            s = q
            for _ in range(N):
                s = T[s, 0][0]
            for _ in range(N):
                good &= T[s, 0][1] == 0
                s = T[s, 0][0]
        if good:
            yield code, T


def recovers(T):
    # Every census state is reachable, so these targets are exactly the
    # states reachable by a nonempty path, including a recurrent start.
    return all(T[q, 0][1] != T[q, 1][1] for q, _ in T.values())


def codes(name, keep):
    out = set()
    for line in open(M / name):
        p = line.split()
        if p and p[0].isdigit() and keep(p):
            out.add(int(p[0]))
    return out


def parity_words(T, k):
    words = set()
    for x in range(1 << k):
        y, w = x, 0
        for t in range(k):
            w |= (y & 1) << t
            y = step(T, N, y)
        words.add(w)
    return len(words)


def rule_key(T):
    """Smallest census code of the same transition table under any start."""
    best = None
    for s0 in range(N):
        order = [s0]
        for q in order:
            for b in range(2):
                if T[q, b][0] not in order:
                    order.append(T[q, b][0])
        if len(order) < N:
            continue
        ren = {q: i for i, q in enumerate(order)}
        code = 0
        for q in reversed(order):
            for b in (1, 0):
                nq, o = T[q, b]
                code = code * 6 + 2 * ren[nq] + o
        best = code if best is None else min(best, code)
    return best


def v2(z):
    return (z & -z).bit_length() - 1


def expands_exactly(T, trials, rng):
    for _ in range(trials):
        m = rng.randrange(1, 30)
        x = rng.getrandbits(40)
        y = x ^ (1 << m) ^ (rng.getrandbits(8) << (m + 1))
        if v2(step(T, N, x) - step(T, N, y)) != m - 1:
            return False
    return True


def main():
    open_cyc = codes("p3b.txt", lambda p: p[1] == "None")
    open_grow = codes("g3.txt", lambda p: p[1] == "None")
    growth_cert = codes("g3.txt", lambda p: p[1] != "None")
    div_all = codes("d3.txt", lambda p: True)
    pumped = div_all - set(codes("g3.txt", lambda p: True))
    rows = {}
    copy = []
    total = 0
    permuting = 0
    for code, T in census():
        total += 1
        all_rows = all(T[q, 0][1] != T[q, 1][1] for q in range(N))
        permuting += all_rows
        # A shortest nonempty path to any target has at most N edges.
        # A bad row therefore causes a collision by reading N + 1.
        assert recovers(T) == (parity_words(T, N + 1) == 1 << (N + 1)), code
        st = ("open, all tests cycle" if code in open_cyc else
              "open, some test grows" if code in open_grow else
              "proved divergent (growth)" if code in growth_cert else
              "proved divergent (pumping)" if code in pumped else
              "width certified")
        if recovers(T) and not all_rows:
            assert st == "width certified", code
        r = rows.setdefault(st, [0, 0])
        r[0] += 1
        r[1] += recovers(T)
        if all(T[q, b][1] == b for q in range(N) for b in range(2)):
            copy.append(code)
    print("census tables:", total, "permuting all rows:", permuting)
    for st, (a, b) in sorted(rows.items()):
        print("  %-28s %5d tables, %4d recover parity (%.1f%%)" % (st, a, b, 100 * b / a))
    a = sum(v[0] for v in rows.values())
    b = sum(v[1] for v in rows.values())
    print("  %-28s %5d tables, %4d recover parity (%.1f%%)" % ("all", a, b, 100 * b / a))
    print("tables copying every emission, including the discarded one:", len(copy))
    c = copy[0]
    T = dec(c, N)
    assert all(step(T, N, x) == x // 2 for x in range(1 << 12))
    print("copy table", c, "tick equals floor(x/2) on x < 4096; recovers parity:", recovers(T))
    for code in RETAINED + [c, 26666]:
        T = dec(code, N)
        res = [parity_words(T, k) == 1 << k for k in range(1, 13)]
        assert recovers(T) and all(res), code
        print("  table %5d recover=%s  parity words bijective mod 2^k for k=1..12: %s"
              % (code, recovers(T), all(res)))
    g, rg = rows["open, some test grows"]
    print("open growers %d, recovering %d; holdouts after the Lean divergence work: %d, all recovering: %s"
          % (g, rg, len(DIV_REMAINING), all(recovers(dec(x, N)) for x in DIV_REMAINING)))
    print("uniform table sample of %d, probability all recover: %.4f"
          % (len(DIV_REMAINING), comb(rg, len(DIV_REMAINING)) / comb(g, len(DIV_REMAINING))))
    grow_rules = {}
    for code, T in census():
        if code in open_grow:
            key = rule_key(T)
            grow_rules.setdefault(key, recovers(T))
            assert grow_rules[key] == recovers(T)
    hold_rules = {rule_key(dec(c, N)) for c in DIV_REMAINING}
    rr = sum(grow_rules.values())
    print("open growers as rules: %d, recovering %d; uniform sample of %d -> probability all recover %.3f"
          % (len(grow_rules), rr, len(hold_rules),
             comb(rr, len(hold_rules)) / comb(len(grow_rules), len(hold_rules))))
    rng = random.Random(20261220)
    rec_tables = [(c, T) for c, T in census() if recovers(T)]
    bad = [c for c, T in rec_tables if not expands_exactly(T, 40, rng)]
    print("exact expansion on %d recovering tables (40 random pairs each): failures %s"
          % (len(rec_tables), bad))
    non = [(c, T) for c, T in census() if not recovers(T)]
    held = sum(expands_exactly(T, 40, rng) for c, T in non)
    print("non-recovering tables that pass the same expansion test: %d of %d" % (held, len(non)))
    lean = ROOT / "lean"
    pump = [int(x) for x in re.findall(r"^\s*\((\d+), phase", (lean / "SmallMachinePumpCases.lean").read_text(), re.M)]
    grow = [int(x) for x in re.findall(r"^\s*⟨(\d+), \d+, \d+, \d+, \[", (lean / "SmallMachineGrowthCases.lean").read_text(), re.M)]
    reg = [int(x) for x in re.findall(r"^\s*\((\d+), \d+, \[", (lean / "SmallMachineRegularCases.lean").read_text(), re.M)]
    direct_text = (lean / "SmallMachineDivergence.lean").read_text().split("def direct : List Nat :=")[1]
    direct = [int(x) for x in re.findall(r"\d+", direct_text.split("]")[0])]
    assert set(open_grow) - set(pump + grow + reg + direct) == set(DIV_REMAINING)
    assert not any(recovers(dec(c, N)) for c in pump)
    remaining = open_grow - set(pump)
    rules = {rule_key(dec(c, N)) for c in remaining}
    print("among the 70, after excluding %d with Lean pumps, %d of %d tables and %d of %d rules recover"
          % (len(open_grow) - len(remaining), sum(recovers(dec(c, N)) for c in remaining),
             len(remaining), sum(grow_rules[r] for r in rules), len(rules)))
    for name, cs in (("pumping", pump), ("numerical comparison", grow), ("invariant language", reg),
                     ("direct", direct)):
        print("Lean %-20s witnesses %3d, recovering %d" % (name, len(cs), sum(recovers(dec(c, N)) for c in cs)))


if __name__ == "__main__":
    main()
