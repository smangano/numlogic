"""Rebuild the 24-representative proofs and independently replay their examples.

From the repository root run python3 -B claude/machines/audit_methods.py.
Requires the pinned Lean and Python 3. No solver or prebuilt Lean files.
"""
from collections import Counter
from pathlib import Path
import tempfile

import audit_families as families
import audit_17169
from audit_families import require
from prove import certify
from show import dec, step

CHECKS = {
    "WidthAudit": "W.bound W.cycles grid_iff checked outside copy_record copy_obstruction",
    "ExpansionAudit": "checked counterexample no_certificate",
    "WeightAudit": "WindowScore.proper Drops.cycles excluded odd_gaps_321 odd_gaps_17169 no_certificate",
    "17169": "checked cycles grid_iff family",
    "MethodAudit": ("mask_obstruction row_obstruction injection_iff no_missing_value "
                    "parity_split onto_obstruction five_onto any_delay any_gap"),
    "OrbitAudit": "checked high_cycle must_skip no_ranking arbitrary_gap wide_gap",
    "WideCycles": "cycle_1611 cycle_20358",
    "Permutation": "bijection escapes_iff",
    "Windows": "two_rules",
    "Cost": "every_code",
    "Injective": "escape_8955",
}

EXTRA = ("Permutation WideCycles Windows U UCell UFront UMersenne UEnvelopeLower RankCore "
         "WidthAudit WeightAudit MethodAudit OrbitAudit ExpansionAudit "
         "CostWindow 17169Cert 17169Arithmetic 17169")

EVALS = """open SmallMachineFamilies SmallMachineMethodAudit SmallMachineOrbitAudit
#eval toString (SmallMachineWidthAudit.witnesses.map fun r => [r.1,r.2.1,r.2.2])
#eval toString (cycles.map fun r => [r.1,r.2.1,r.2.2,floorFor r.1])
#eval toString (SmallMachineExpansionAudit.witnesses.map fun r => r.1 :: r.2)
#eval toString (targets.map fun c => (List.range 4).map (SmallMachineWeightAudit.limit c))
#eval toString retainedCodes
#eval toString (SmallMachineCost.witnesses.map SmallMachineCost.Cert.c)
"""


def orbit(table, x, n):
    values = [x]
    for _ in range(n):
        values.append(step(table, 3, values[-1]))
    return values


def example():
    """Check the joint refutation in the note, including both endpoint multisets."""
    table = dec(23643, 3)
    comparisons = [orbit(table, x, 6)[3::3] for x in (70, 218)]
    require(comparisons == [[221, 599], [151, 445]], "Unexpected weighted example")
    before, after = zip(*comparisons)
    for endpoint in (lambda x: x % 16, lambda x: x >> (x.bit_length() - 4)):
        require(Counter(map(endpoint, before)) == Counter(map(endpoint, after)),
                "Unbalanced endpoints")

    def windows(words):
        return Counter((x >> i) % 16 for x in words for i in range(x.bit_length() - 3))

    require(windows(after) == windows(before) + Counter([5, 10, 15]),
            "Unexpected window surplus")


def report(path):
    data = families.inspect(path)
    families.compare(*data)
    targets = data[2]
    widths, cycles, expansions, limits, retained, cost = families.inspect_modules(
        path, CHECKS, CHECKS, EVALS)
    for rows in widths, cycles, expansions:
        require([r[0] for r in rows] == targets, "Witness order differs from census")
    require(len(limits) == len(targets), "Missing window limits")
    require(certify(dec(1704, 3), 3, 1, 2, 0), "Lost width control")
    require(1710 in cost and not any(certify(dec(1710, 3), 3, 3, k, 6) for k in (3, 4)),
            "Lost weighted control")
    example()
    audit_17169.replay_odd()
    require(audit_17169.DATA.read_text() == audit_17169.lean_certificate(),
            "17169 certificate differs")
    lines = []
    missing = Counter()
    working = Counter()
    high = 0
    for width_row, cycle_row, expansion_row, bounds in zip(widths, cycles, expansions, limits):
        code, a, b = width_row
        table = dec(code, 3)
        for x, k in ((a, 3), (b, 4)):
            trace = orbit(table, x, 3 + k)
            require(trace[-1].bit_length() > max(trace[3].bit_length(), 6)
                    and not certify(table, 3, 3, k, 6), f"Width mismatch on {code}")
        _, seed, period, floor = cycle_row
        loop = orbit(table, seed, period)
        require(loop[-1] == seed and seed not in loop[1:-1] and min(loop) >= floor,
                f"Cycle mismatch on {code}")
        high += min(loop) >= 256
        traces = [orbit(table, x, 8) for x in expansion_row[1:]]
        require(all(min(t) >= 256 for t in traces) and
                all(any(t[n] <= t[j] for t in traces) for n in range(1, 9) for j in range(n)),
                f"Uniform growth witness mismatch on {code}")
        permutes = all(table[q, 0][1] != table[q, 1][1] for q in range(3))
        require(permutes == (code in retained), f"Parity mismatch on {code}")
        for j, bound in enumerate(bounds):
            for k in range(1, 5):
                for h in range(bound + 1, 5):
                    if code == 17169:  # SmallMachine17169.grid_iff
                        require(h == 4 and j >= 2, "Unexpected 17169 setting")
                        if k in (2, 4):
                            working[code] += 1
                    elif not (code == 321 and h == 2 and k in (1, 3)):
                        missing[code] += 1
        reading = "retain" if permutes else "lose"
        lines.append(f"| {code} | {reading} | {seed} | {period} | {min(loop)} | "
                     f"{a}, {b} | {missing[code]} |")
    require(high == 22 and missing == {321: 20} and working == {17169: 4},
            "Unexpected coverage")
    table = "\n".join(lines)
    print(table)
    note = families.ROOT / "notes" / "small-machine-methods.md"
    require(table in note.read_text(), "Representative table differs from the note")
    print("24 original representatives. Weighted cases: 1,512 excluded, 4 feasible, 20 open.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        build_dir = Path(directory)
        families.build(build_dir, EXTRA)
        report(build_dir)
