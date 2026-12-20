"""Check the 40-table classification, the solved Gray table and the arithmetic models.

Run from the project root with Python 3 and Lean 4.29.0. No external packages.
The archived sets come from the separately audited cycling and divergence modules.
"""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from pathlib import Path
import json
import os
import subprocess
import tempfile

from show import dec, step

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
MODULES = "Families CopyRaw Parents FiveArithmetic".split()
CHECKS = {
    "Families": "renamed census reduced partition lost retained",
    "Factors": "equivalent gate_equivalent final_census final_represented",
    "Gray": "cycles width_bound high_returns high_first_return",
    "Toy": "mersenne odd_run descent reaches_one cycle",
    "ToyMinimal": "minimal rigid five_states",
    "Five": "four two",
    "FiveArithmetic": "realized classified shortcut distinct first_difference ordered_iff",
    "Parents": "both prescribed",
    "CopyRaw": "prefix_return power_record escapes late_record",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(path, extra=""):
    env = dict(os.environ, LEAN_PATH=str(path))

    def compile_chain(names):
        for suffix in names.split():
            name = "SmallMachine" + suffix
            print("Checking", name, flush=True)
            subprocess.run(["lean", "-o", path / (name + ".olean"), name + ".lean"],
                           env=env, cwd=LEAN, check=True)

    compile_chain("Slow Pump Bound Growth Regular Cost Credit")
    with ThreadPoolExecutor(max_workers=2) as pool:
        cost = pool.submit(compile_chain, "CostCases")
        credit = pool.submit(compile_chain, "CreditCases")
        compile_chain("Injective PumpCases GrowthCases RegularCases Prefix Sweep Divergence "
                      "Remainder Column GrayRule Gray Toy ToyMinimal Five FiveArithmetic "
                      "CopyRaw Parents")
        cost.result()
        credit.result()
    compile_chain("Cycling Factors Families " + extra)


def inspect_modules(path, modules, checks, evaluations):
    """Check theorem dependencies and read one JSON-compatible list per #eval."""
    names = [f"SmallMachine{mod}.{name}" for mod, group in checks.items()
             for name in group.split()]
    query = "".join(f"import SmallMachine{mod}\n" for mod in modules)
    query += "".join(f"#print axioms {name}\n" for name in names)
    query += evaluations
    result = subprocess.run(["lean", "--stdin"], input=query, cwd=LEAN,
                            env=dict(os.environ, LEAN_PATH=str(path)), capture_output=True,
                            text=True)
    require(result.returncode == 0, result.stdout + result.stderr)
    lines = result.stdout.splitlines()
    require(len(lines) == len(names) + evaluations.count("#eval"), result.stdout)
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for name, line in zip(names, lines):
        prefix = f"'{name}' depends on axioms: ["
        require(line == f"'{name}' does not depend on any axioms" or
                (line.startswith(prefix) and line.endswith("]") and
                 set(line[len(prefix):-1].split(", ")) <= allowed), line)
    print(len(names), "theorems passed the axiom check.")
    return [json.loads(json.loads(s)) for s in lines[len(names):]]


def inspect(path):
    lists, groups = inspect_modules(path, MODULES, CHECKS, """open SmallMachineFamilies SmallMachineFactors
#eval toString [original, unresolved, targets, original.map representative]
#eval toString families
""")
    return (*lists, groups)


def canonical(table):
    """Lexicographically least row digits over all six choices of state names."""
    return min("".join(str(2 * p.index(table[q, b][0]) + table[q, b][1])
                       for q in p for b in (0, 1)) for p in permutations(range(3)))


def compare(original, unresolved, targets, projected, groups):
    require(len(set(original)) == 40 and set(original) - {29132} == set(unresolved),
            "Unexpected initial partition")
    rep = dict(zip(original, projected))
    require(len(set(targets)) == 24 and {rep[c] for c in unresolved} == set(targets),
            "Unexpected representatives")
    by_rule = defaultdict(list)
    for c in sorted(original):
        by_rule[canonical(dec(c, 3))].append(c)
    require(groups == [by_rule[k] for k in sorted(by_rule)], "Renaming mismatch")
    print("Rule    States with equal emissions | Original codes -> audit representatives")
    counts = [0, 0, 0]
    for rule, codes in sorted(by_rule.items()):
        table = dec(codes[0], 3)
        loss = sum(table[q, 0][1] == table[q, 1][1] for q in range(3))
        counts[loss] += len(codes)
        final = sorted({rep[c] for c in codes if c in unresolved})
        require(set(final) <= set(codes), "Projection crossed rule groups")
        print(rule, loss, codes, "->", final)
    require(counts == [10, 21, 9], "Unexpected emission counts")
    print("40 tables, 17 rules. After Gray reduction: 39 tables, 24 audit representatives.")


def examples():
    def orbit(c, x, n):
        table = dec(c, 3)
        values = [x]
        for _ in range(n):
            values.append(step(table, 3, values[-1]))
        return values

    require(orbit(29132, 127, 16) ==
            [127, 191, 159, 239, 135, 203, 169, 254, 128, 193, 162,
             242, 138, 206, 168, 253, 128], "Gray cycle mismatch")
    require(orbit(39627, 63, 6) == [63, 95, 143, 87, 131, 69, 40],
            "Six-tick example mismatch")
    require([step(dec(1494, 3), 3, x) for x in (2, 25)] == [7, 7],
            "Copy-flip parent mismatch")
    print("Worked examples agree with show.py.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        directory = Path(directory)
        build(directory)
        compare(*inspect(directory))
    examples()
