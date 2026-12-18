"""Find nonnegative integer window weights on a recorded aligned-pair orbit.

Optional discovery dependencies are NumPy, SciPy (with optimize.milp), and
SymPy. The separate CollatzColumnBalance.py verifier uses the standard library.
"""

import argparse
import math

from CollatzColumnBalance import read_recorded_path, verify, weighted_window


def short_kernel_vectors(labels, width):
    """Extract short exact integer relations among the shifted label columns."""
    from sympy import Matrix, eye

    count = len(labels) - width + 1
    differences = Matrix(width - 1, count, lambda t, i: labels[i + t + 1] - labels[i])
    # An integer combination of these rows is [weights | 10000 * discrepancies].
    # Only rows with an exactly zero discrepancy can become a certificate.
    embedded = eye(count).row_join(10000 * differences.T)
    vectors = []
    for row in embedded.lll().tolist():
        if all(value == 0 for value in row[count:]):
            vectors.append([int(value) for value in row[:count]])
    return vectors


def search(labels, states, width, seconds):
    """Try the positive part of the extracted lattice, then check its witness."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    vectors = short_kernel_vectors(labels, width)
    if not vectors:
        return None
    basis = np.asarray(vectors, dtype=float)
    count = basis.shape[1]
    # A nonnegative, nonzero weight vector makes the initial sum positive.
    constraints = LinearConstraint(
        np.vstack([basis.T, basis.sum(axis=1)]),
        np.r_[np.zeros(count), 1.0],
        np.full(count + 1, np.inf),
    )
    growth = np.array([(9 / 8) ** i for i in range(count)])
    result = milp(
        basis @ growth,
        integrality=np.ones(len(vectors)),
        bounds=Bounds(-np.inf, np.inf),
        constraints=constraints,
        options={'time_limit': seconds, 'mip_rel_gap': 0},
    )
    if result.x is None:
        return None
    coordinates = [round(float(value)) for value in result.x]
    weights = [sum(coefficient * vector[i] for coefficient, vector in zip(coordinates, vectors))
               for i in range(count)]
    if min(weights) < 0 or not any(weights):
        return None
    witness = weighted_window(labels, weights, width)
    verify(witness, labels, states)
    return weights, witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=60, help='row in the recorded minimum-seed table')
    parser.add_argument('--width', type=int, default=26, help='number of columns to balance')
    parser.add_argument('--seconds', type=float, default=3.0, help='time limit for the integer solver')
    args = parser.parse_args()
    if not 2 <= args.width <= args.pairs <= 60:
        parser.error('choose 2 <= width <= pairs <= 60')
    if not math.isfinite(args.seconds) or args.seconds <= 0:
        parser.error('--seconds must be positive and finite')
    try:
        labels, states = read_recorded_path(args.pairs)
        found = search(labels, states, args.width, args.seconds)
    except (ImportError, ValueError) as err:
        parser.error(str(err))
    if found is None:
        print('The extracted lattice and solver budget produced no verified certificate.')
        return
    weights, witness = found
    print(f'weights = {weights}')
    print(f'{args.width} columns, column sum {witness.column_sum}, total weight {sum(weights)}, '
          f'w0 >= {witness.lower_bound:,}')


if __name__ == '__main__':
    main()
