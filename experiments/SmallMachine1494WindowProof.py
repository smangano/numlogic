"""Generate optional resolution hints for Claude's K=2,3 bounds.

Run with --write lean/SmallMachine1494WindowTrace.lean. Uses CaDiCaL 3.1.0.
The checked-in trace only needs Lean to replay. The Lean premise decoder
and the soundness proof do not trust this script or the external solver.
"""
import argparse
import itertools
import subprocess
import tempfile
from pathlib import Path


def formula(k, n):
    """Yield (Lean premise reference, DIMACS literals) for each local clause."""
    width = 2 * k + 1

    def atom(i, t, ch):
        return 1 + (i * width + t) * 3 + ch

    def code(op, i=0, t=0, arg=0):
        return op + 8 * i + 128 * t + 1024 * arg

    for i in range(n + 2):
        for t in range(width):
            a, b, d = (atom(i, t, s) for s in range(3))
            if not i:
                yield code(0, t=t), [-d]
            if i == 1 and t == k:
                yield code(1), [d]
                yield code(2), [a]
            for x, y in itertools.product(range(2), repeat=2):
                yield code(3, i, t, x + 2*y), [
                    -a if x else a, -b if y else b, d if x ^ y else -d]
            if i:
                for s in range(t + k, width):
                    for p, q in itertools.product([1, 0], repeat=2):
                        yield code(4, i-1, t, p + 2*q + 4*s), [
                            -atom(i-1+p, t, 2), -atom(i-1+q, s, 2)]
            if i >= 2 and t + 1 < width:
                for ch in range(2):
                    cells = [atom(j, r, ch) for j, r in
                             [(i-2, t), (i-1, t), (i, t), (i-1, t+1), (i, t+1)]]
                    for u, w, m, p in itertools.product(range(2), repeat=4):
                        v = m ^ (p & (u | w))
                        forbidden = [1-v, u, w, m, p]
                        yield code(5, i-2, t, ch + 2*u + 4*w + 8*m + 16*p), [
                            -j if x else j for j, x in zip(cells, forbidden)]


def dependencies(clauses, path):
    """Reverse the LRAT propagation trails, retaining only the conflict cones."""
    hints = {}
    for line in path.read_text().splitlines():
        if ' d ' in line:
            continue
        i, *xs = map(int, line.split())
        split = xs.index(0)
        clauses[i] = set(xs[:split])
        hints[i] = xs[split+1:-1]
    assert not clauses[i]
    needed = {i}
    chains = {}
    for i in reversed(hints):
        if i not in needed:
            continue
        seen = {-x for x in clauses[i]}
        trail = []
        for j in hints[i]:
            unforced = [x for x in clauses[j] if -x not in seen]
            if not unforced:
                break
            x, = unforced
            trail.append((j, x))
            seen.add(x)
        else:
            raise ValueError('Missing conflict')
        result = clauses[j].copy()
        chain = [j]
        for h, x in reversed(trail):
            if -x in result:
                result.remove(-x)
                result.update(clauses[h] - {x})
                chain.append(h)
        assert result <= clauses[i]
        needed.update(chain)
        chains[i] = chain
    return chains


def resolve(k, n, solver):
    width = 2*k+1
    rows = list(formula(k, n))
    refs = {i: code for i, (code, _) in enumerate(rows, 1)}
    clauses = {i: set(c) for i, (_, c) in enumerate(rows, 1)}
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = Path(tmp)/'window.cnf', Path(tmp)/'window.lrat'
        cnf.write_text(f'p cnf {3*width*(n+2)} {len(rows)}\n' +
                       ''.join(' '.join(map(str, c)) + ' 0\n' for _, c in rows))
        p = subprocess.run([solver, '-q', '--lrat', '--no-binary', '--plain',
                            cnf, proof], stdout=subprocess.PIPE)
        if p.returncode != 20:
            raise ValueError(f'Expected UNSAT, got exit code {p.returncode}')
        chains = dependencies(clauses, proof)
    assert max(refs.values()) < 32768 and len(chains) <= 4096
    lines = []
    for i in reversed(chains):
        first, *rest = chains[i]
        result = clauses[first].copy()
        commands = []
        for j in rest:
            # An earlier line may already have derived a stronger clause.
            pivots = [x for x in result if -x in clauses[j]]
            if not pivots:
                continue
            x, = pivots
            result = (result | clauses[j]) - {x, -x}
            row, rem = divmod(abs(x)-1, 3*width)
            tick, channel = divmod(rem, 3)
            pivot = 32*row + 4*tick + channel
            commands.append(refs[j] + ((x < 0) << 16) + (pivot << 17))
        assert result <= clauses[i] and len(commands) <= 128
        clauses[i] = result
        z = 1
        for command in reversed(commands):
            z = (z << 26) + command
        refs[i] = 32768 + len(lines)
        lines.append((z << 16) + refs[first])
    assert not result
    print(f'K={k}: {len(rows)} premises, {len(lines)} resolution chains')
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, required=True)
    parser.add_argument('--solver', default='cadical')
    args = parser.parse_args()
    text = ['-- Generated by experiments/SmallMachine1494WindowProof.py.',
            '-- Untrusted hints. The final check is in SmallMachine1494Window.',
            'namespace SmallMachine1494Window', '']
    for k, n in [(2, 6), (3, 8)]:
        lines = resolve(k, n, args.solver)
        blocks = []
        for i in range(0, len(lines), 128):
            name = f'trace{k}block{i//128}'
            blocks.append(name)
            text.append(f'private def {name} : List Nat := [')
            text.append(',\n'.join(f'  {z:#x}' for z in lines[i:i+128]) + ']\n')
        text.append(f'def trace{k} : List Nat := List.flatten [')
        text.append('  ' + ', '.join(blocks) + ']\n')
    text.append('end SmallMachine1494Window\n')
    args.write.write_text('\n'.join(text))


if __name__ == '__main__':
    main()
