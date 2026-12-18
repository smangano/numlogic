"""Reproduce the five-state U proof, examples and independent finite checks.

Uses only Python 3, the pinned Lean toolchain and the existing invtree decoder.
Run with python3 -B claude/machines/audit_alternative.py from the repo root.
"""

import os
from pathlib import Path
import subprocess
import tempfile

from invtree import fwd

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
MODULES = """
Slow Pump Regular Toy ToyMinimal Five FiveArithmetic
U UCell UFront USparse UConvergence UDeadline UMersenne UComparison
""".split()
THEOREMS = ["SmallMachineFiveArithmetic." + name for name in
            ("realized", "classified", "distinct", "shortcut")]
THEOREMS += ["SmallMachineU." + name for name in """
clock odd_cell guard_step clear_step alternating Sparse.odd_pair Sparse.even_pair
sparse_time arrival bounded_time width_cap convergence only_cycle alternative
level_iff simultaneous width_sharp_iff shortcut_mersenne agreement_hit
restart_disagreement nine_contrast
""".split()]


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def build(modules=MODULES, theorems=THEOREMS,
          imports=('UDeadline', 'UMersenne', 'UComparison')):
    with tempfile.TemporaryDirectory() as directory:
        env = dict(os.environ, LEAN_PATH=directory)
        for suffix in modules:
            module = 'SmallMachine' + suffix
            print('Checking', module, flush=True)
            subprocess.run(['lean', '-o', Path(directory) / (module + '.olean'),
                            module + '.lean'], env=env, cwd=LEAN, check=True)
        query = ''.join('import SmallMachine' + suffix + '\n' for suffix in imports)
        query += ''.join('#print axioms ' + theorem + '\n' for theorem in theorems)
        result = subprocess.run(['lean', '--stdin'], input=query, cwd=ROOT, env=env,
                                capture_output=True, text=True)
        require(result.returncode == 0, result.stdout + result.stderr)
        reports = result.stdout.splitlines()
        require(len(reports) == len(theorems), result.stdout)
        for name, line in zip(theorems, reports):
            prefix = f"'{name}' depends on axioms: ["
            require(line == f"'{name}' does not depend on any axioms" or
                    (line.startswith(prefix) and line.endswith(']') and
                     set(line[len(prefix):-1].split(', ')) <=
                     {'propext', 'Classical.choice', 'Quot.sound'}), line)
        print(len(theorems), 'theorems passed the axiom check.')


def cell(x):
    if not x & 1:
        return x >> 1
    return (x >> 1) ^ ((x << 1) & ~x)


def verify_words(bits=16):
    longest = (0, 0)
    for x in range(1, 1 << bits):
        n = x.bit_length()
        require(cell(x) == fwd(x, 2), ('decoder', x))
        if x & 1:
            mask = x & ~(x << 1) & ~(x << 2) & ~7
            require(cell(x) == fwd(x, 1) + mask, ('correction', x))
        y = x
        for _ in range(n - 1):
            y = cell(y)
        odd_positions = 2 * ((4**n - 1) // 3)
        require(y & odd_positions == 0, ('alternating', x, y))
        require((cell(y).bit_length() == 2*n) == (x == (1 << n) - 1),
                ('width at tick n', x))
        y = x
        deadline = n*(n+2)-1
        for t in range(deadline + 1):
            require(0 < y.bit_length() <= 2*n, ('width', x, t, y))
            if y == 1:
                break
            y = cell(y)
        require(y == 1 and (deadline - t) % 2 == 0, ('deadline', x))
        if t > longest[0]:
            longest = t, x
    print(f'All {2**bits-1} positive inputs below 2^{bits} passed.'
          f' Longest first hit {longest[0]} at seed {longest[1]}.')


def examples():
    for start, ticks in [(27, 12), (9, 3), (255, 8)]:
        orbit = [start]
        for _ in range(ticks):
            orbit.append(cell(orbit[-1]))
        print('U', *orbit)
    # Independently replay the lower-bound example from paper/five-state-time.md.
    a = 0x18deef630019ceef6adef7001
    require(a.bit_length() == 97, 'degree')
    x = sum(((a >> i) & 1) << (2*i) for i in range(a.bit_length()))
    for _ in range(407):
        require(a > 1 and x > 1 and cell(x) > 1, 'early hit')
        a = (a >> 1) ^ (a if a & 1 else 0)
        x = cell(cell(x))
    require(a == x == 1, 'late hit')
    print('193-bit seed first reaches 1 after 814 ticks.')


if __name__ == '__main__':
    build()
    verify_words()
    examples()
