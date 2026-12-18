"""Count the 60-bit words accepted by three fixed column certificates.

Run with Python and SymPy. All matrix operations, comparisons and enumeration
bounds are exact.
"""

from fractions import Fraction
from itertools import count, product
from math import prod

from sympy import Matrix, eye

from CollatzColumnBalance import WEIGHTS_60, read_recorded_path, verify, weighted_window


def binary_fiber(matrix, known):
    """Find every binary word with the same matrix product as a known word."""
    rows, width = matrix.shape
    # Every vector in this row lattice is (v, 512 A v), writing v as a
    # column on the right. Scaling helps LLL expose the kernel as short rows.
    augmented = eye(width).row_join(512 * matrix.T)
    reduced, change = augmented.lll_transform()
    assert change * augmented == reduced
    assert abs(change.det(method="domain-ge")) == 1
    kernel = [row[:width] for row in reduced.tolist() if not any(row[width:])]
    assert matrix.rank() == rows and len(kernel) == width - rows
    # Unimodularity preserves the integer lattice. The remaining 'rows'
    # appended vectors span a space of dimension 'rows' and are independent.
    # Therefore every integer kernel vector uses only the retained rows.

    # Write a candidate word as e + Kᵀu, with e the recorded word. The
    # vector 2(e+Kᵀu)-1 has odd entries. Its square norm is at most 'width'
    # exactly when every entry is ±1. This makes the sphere test exact.
    basis = 2 * Matrix(kernel)
    target = Matrix([1 - 2 * bit for bit in known])
    lower, diagonal = (basis * basis.T).LDLdecomposition(hermitian=False)
    dim = len(kernel)
    weights = [Fraction(diagonal[j, j]) for j in range(dim)]
    assert all(weight > 0 for weight in weights)
    centers = list(map(Fraction, diagonal.inv() * lower.inv() * basis * target))
    lower = [[Fraction(x) for x in row] for row in lower.tolist()]
    answers = []
    nodes = 0

    def visit(i, assigned, remaining):
        nonlocal nodes
        if i < 0:
            word = Matrix(known) + basis.T * Matrix(assigned) / 2
            assert all(bit in (0, 1) for bit in word)
            assert matrix * word == matrix * Matrix(known)
            answers.append("".join(map(str, word)))
            return
        nodes += 1
        # Complete the square using the rational LDLᵀ identity. In each
        # direction the first failed integer ends this branch, with no
        # square root or floating-point bound.
        center = centers[i] - sum(
            lower[j][i] * assigned[j - i - 1] for j in range(i + 1, dim)
        )
        left = center.numerator // center.denominator
        for candidates in (count(left, -1), count(left + 1, 1)):
            for value in candidates:
                rest = remaining - weights[i] * (value - center) ** 2
                if rest < 0:
                    break
                visit(i - 1, [value] + assigned, rest)

    # The original radius squared is width = ||target||², so the
    # completed-square radius is just the squared projected target norm.
    radius = sum(weight * coefficient**2 for weight, coefficient in zip(weights, centers))
    visit(dim - 1, [], radius)
    return nodes, sorted(answers)


def triple_count(width, starts, length, column_sum):
    """Count assignments component by component for three overlapping windows."""
    edges = [tuple(start + t for start in starts) for t in range(length)]
    free_bits = width - len({i for edge in edges for i in edge})
    factors = []
    while edges:
        component = []
        frontier = [edges.pop()]
        positions = set()
        while frontier:
            edge = frontier.pop()
            component.append(edge)
            positions.update(edge)
            for other in edges.copy():
                if not set(edge).isdisjoint(other):
                    frontier.append(other)
                    edges.remove(other)
        indices = sorted(positions)
        factor = 0
        for values in product((0, 1), repeat=len(indices)):
            assignment = dict(zip(indices, values))
            if all(sum(assignment[i] for i in edge) == column_sum for edge in component):
                factor += 1
        factors.append(factor)
    return free_bits, sorted(factors), 2**free_bits * prod(factors)


def forced_extension_count(weights, length, column_sum):
    """After the initial bits each column fixes one new binary label."""
    last = len(weights) - 1
    assert weights[last] > 0
    earlier = [(j, weight) for j, weight in enumerate(weights[:-1]) if weight]
    accepted = 0
    for prefix in range(2**last):
        word = prefix
        for t in range(length):
            subtotal = sum(weight * ((word >> (t + j)) & 1) for j, weight in earlier)
            missing = column_sum - subtotal
            if missing == weights[last]:
                word |= 1 << (t + last)
            elif missing != 0:
                break
        else:
            accepted += 1
    return accepted


def main():
    word, states = read_recorded_path(60)
    recorded = "".join(map(str, word))
    matrix = Matrix([[0] * t + list(WEIGHTS_60) + [0] * (25 - t) for t in range(26)])
    assert list(matrix * Matrix(word)) == [98] * 26
    nodes, answers = binary_fiber(matrix, word)
    assert answers == sorted([recorded, recorded[1:] + "0"])
    print(f"Weighted certificate: {len(answers)} words, {nodes} internal enumeration nodes")
    print(*answers, sep="\n")

    free_bits, factors, total = triple_count(60, (18, 26, 38), 12, 2)
    assert (free_bits, factors) == (28, [3] * 4 + [5] * 4)
    print(f"Three-window certificate: {total:,} words, {free_bits} free bits, component counts {factors}")

    sparse = {0: 1, 2: 2, 5: 1, 11: 1, 17: 1, 18: 1}
    weights = [sparse.get(i, 0) for i in range(max(sparse) + 1)]
    witness = weighted_window(word[:30], weights, 12)
    assert witness.column_sum == 4 and witness.lower_bound == 2779396785
    verify(witness, word[:30], states)
    prefixes = forced_extension_count(weights, 12, 4)
    assert prefixes == 35
    print(f"Thirty-label certificate: {prefixes} prefixes, {prefixes * 2**30:,} words, "
          f"seed bound {witness.lower_bound:,}")


if __name__ == "__main__":
    main()
