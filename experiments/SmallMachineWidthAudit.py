"""Audit existing three-state census records. Run from the repository root.

This is a cross-tabulation and a replay of counterexamples, not a new census.
For the original all-input checks see claude/machines/prove.py (J=3, K=4),
prove2.py, audit_cycles.py and audit_families.py. No learned selection.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "claude" / "machines"
sys.path.insert(0, str(ARCHIVE))
from show import dec, step
from prove import certify

# Two p3 rejections need examples beyond the archived 12-bit inputs.
# Recovered from the rejecting paths in prove.py, replayed below using show.py.
ADDITIONAL = {5016: 21067, 16953: 10533}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(name):
    result = {}
    for line in (ARCHIVE / name).read_text().splitlines():
        code, record = line.split(" ", 1)
        require(int(code) not in result, f"Repeated table in {name}")
        result[int(code)] = record.split(" maxcyc=")[0]
    return result


def groups():
    first, second = rows("p3.txt"), rows("p3b.txt")
    archived = [int(s.split()[1].split("=")[1])
                for s in (ARCHIVE / "z3.txt").read_text().splitlines()
                if s.startswith("CONV-UNPROVED ")]
    require(list(first) == archived, "First pass differs from z3.txt")
    yes = {c for c, r in first.items() if r != "None"}
    require(set(first) - yes == set(second), "Inconsistent second pass")
    require({c: r for c, r in second.items() if r != "None"} == {21164: "(4, 1, 2)"},
            "Check second-pass certificate")
    for c in sorted(yes | {21164}):
        j, k, floor = literal_eval(first[c] if c in yes else second[c])
        require((0 <= j <= 3 and 1 <= k <= 4 and 0 <= floor <= 6) == (c in yes),
                f"Unexpected parameter range for {c}")
        require(certify(dec(c, 3), 3, j, k, floor), f"Invalid certificate for {c}")
    lean = (ROOT / "lean" / "SmallMachineCycling.lean").read_text()

    def codes(name):
        block = lean.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0]
        return set(map(int, re.findall(r"\d+", block)))

    candidates, remaining = codes("candidates"), codes("remaining")
    require((len(candidates), len(remaining)) == (100, 34), "Changed Lean census")
    require(candidates == set(second) - {21164} and remaining <= candidates,
            "Check SmallMachineCycling.census")
    require(29132 in remaining, "Check SmallMachineGray.cycles")
    # SmallMachineCycling.handoff covers the difference, Gray covers 29132.
    no = (candidates - remaining) | {29132, 21164}
    return yes, no, remaining - {29132}


def field(a, b):
    """Six raw canonical rows, two independently editable fields per row."""
    changes = []
    for _ in range(6):
        a, x = divmod(a, 6)
        b, y = divmod(b, 6)
        if x % 2 != y % 2:
            changes.append("output")
        if x // 2 != y // 2:
            changes.append("destination")
    return changes[0] if len(changes) == 1 else None


def family(code):
    """Ignore the start state and rename the three states in every possible way."""
    table = dec(code, 3)
    return min(tuple((p.index(table[q, b][0]), table[q, b][1])
                     for q in p for b in (0, 1)) for p in permutations(range(3)))


def component_sizes(edges, families):
    """Count edges in each component when starts and state names are ignored."""
    graph = {}
    for a, b, _ in edges:
        u, v = families[a], families[b]
        graph.setdefault(u, set()).add(v)
        graph.setdefault(v, set()).add(u)
    sizes = []
    while graph:
        todo = {next(iter(graph))}
        seen = set()
        while todo:
            u = todo.pop()
            seen.add(u)
            todo.update(graph.pop(u) - seen)
        sizes.append(sum(families[a] in seen for a, _, _ in edges))
    return sorted(sizes, reverse=True)


def trace(table, seed):
    values = [seed]
    for _ in range(7):
        values.append(step(table, 3, values[-1]))
    return values


def counterexamples(code):
    """Find actual violations of W(3,3,6) and W(3,4,6) on archived starts."""
    table, found = dec(code, 3), {}
    for seed in range(4096):
        values = trace(table, seed)
        limit = max(values[3].bit_length(), 6)
        for t in (6, 7):
            if t not in found and values[t].bit_length() > limit:
                found[t] = seed
        if len(found) == 2:
            break
    return found


def main():
    yes, no, unresolved = groups()
    print("Within bounded class / outside and cycling / unresolved:",
          len(yes), len(no), len(unresolved))
    edges = [(a, b, kind) for a, b in combinations(sorted(yes | no), 2)
             if (kind := field(a, b))]
    cross = [(a, b, kind) if a in yes else (b, a, kind)
             for a, b, kind in edges if (a in yes) != (b in yes)]
    print("All one-field edges within the cycling subset:", len(edges))
    print("Crossing edges:", len(cross), dict(Counter(k for _, _, k in cross)))
    print("Distinct endpoints:", len({a for a, _, _ in cross}),
          len({b for _, b, _ in cross}))
    groups_by_code = {c: family(c) for c in yes | no}
    pairs = {(groups_by_code[a], groups_by_code[b]) for a, b, _ in cross}
    print("Families in the cycling subset:", len(set(groups_by_code.values())))
    print("Distinct ordered family pairs:", len(pairs))
    print("Component edge counts, crossings only:", component_sizes(cross, groups_by_code))
    print("Component edge counts, all pairs:", component_sizes(edges, groups_by_code))
    # Use the same archived starts for both groups. A missing witness
    # leaves a table unmarked, never certified.
    violations = {c: counterexamples(c) for c in sorted(yes | no)}
    for bound in (256, 4096):
        seen = {b for b, v in violations.items() if len(v) == 2 and max(v.values()) < bound}
        require(seen <= no, "A counterexample contradicts an archived certificate")
        flagged = [(a, b) for a, b, _ in edges if (a in seen) != (b in seen)]
        correct = sum((a in yes) != (b in yes) for a, b in flagged)
        print(f"Starts 0..{bound-1}: two violations for {len(seen)}/{len(no)} tables,"
              f" {len(flagged)} flags, {correct}/{len(cross)} crossings,"
              f" {len(flagged)-correct} false positives")
    require({c for c in no if len(violations[c]) < 2} == set(ADDITIONAL),
            "Recheck witness coverage")
    for code, seed in ADDITIONAL.items():
        values = trace(dec(code, 3), seed)
        require(all(values[t].bit_length() > max(values[3].bit_length(), 6)
                    for t in (6, 7)), f"Bad witness for {code}")
        print(f"{code}, both violations, start {seed}:", values)
    require(family(5016) == family(16953), "Different remaining families")
    require(1704 in yes and 1710 in no and field(1704, 1710) == "output",
            "Example is no longer a one-bit crossing")
    for t, seed in violations[1710].items():
        print(f"1710, violation at tick {t}, start {seed}:", trace(dec(1710, 3), seed))
    require(field(29096, 29132) == "output" and
            all(dec(29096, 3)[q, 0][1] == 0 for q in range(3)), "Check Gray pair")


if __name__ == "__main__":
    main()
