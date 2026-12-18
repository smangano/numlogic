"""Search one recorded aligned-pair path for exact several-window seed bounds."""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from CollatzPairChecks import check_path


# Positions 0 through 34 of the archived 60-pair word. Discovery used lattice
# reduction and an integer optimizer; neither is needed to check the witness.
WEIGHTS_60 = (9, 0, 8, 2, 1, 2, 2, 1, 5, 3, 2, 6, 2, 4, 3, 2, 0, 8, 7,
              10, 4, 0, 2, 2, 2, 11, 4, 13, 5, 6, 4, 5, 3, 4, 4)
SEPARATOR_60 = (189, -473, 374, -247, 167, -65, 284, -502, 271, -425, 127,
                -298, 441, -54, 149, -291, -37, -83, 12, -33, 172, -181,
                498, -102, 135, 247)


@dataclass(frozen=True)
class Witness:
    starts: tuple[int, ...]
    length: int
    column_sum: int | None  # None means that the two windows agree.
    lower_bound: int
    weights: tuple[int, ...] | None = None


def ceiling_ratio(numerator, denominator):
    return -(-numerator // denominator)


def balance_bound(length, column_sum, total_weight, denominator, scaled_weight_sum):
    return ceiling_ratio((8**length + total_weight - column_sum) * denominator,
                         scaled_weight_sum) - 1


def strongest_windows(labels, arity):
    """Compare all forward windows with distinct starts using integer arithmetic."""
    size = len(labels)
    # With this common denominator each weight is exactly D * (9/8)^i.
    denominator = 8 ** (size - 1)
    weights = [9**i * 8 ** (size - 1 - i) for i in range(size)]
    best = None
    for starts in combinations(range(size), arity):
        stop = size - starts[-1]
        length = 1
        if arity == 2 and labels[starts[0]] == labels[starts[1]]:
            left, right = starts
            while length < stop and labels[left + length] == labels[right + length]:
                length += 1
            # 8^k <= w_j - w_i <= (w0+1) (alpha^j - alpha^i).
            bound = ceiling_ratio(8**length * denominator,
                                  weights[right] - weights[left]) - 1
            column_sum = None
        else:
            column_sum = sum(labels[i] for i in starts)
            while length < stop and sum(labels[i + length] for i in starts) == column_sum:
                length += 1
            # 8^k <= c-m + (w0+1) sum(alpha^i).
            bound = balance_bound(length, column_sum, arity, denominator,
                                  sum(weights[i] for i in starts))
        if best is None or best.lower_bound < bound:
            best = Witness(starts, length, column_sum, bound)
    return best


def weighted_window(labels, weights, length):
    """Check a dense list of nonnegative integer weights indexed by start."""
    if not weights or any(type(w) is not int or w < 0 for w in weights) or not any(weights):
        raise ValueError('weights must be nonnegative integers, with at least one positive weight')
    starts = tuple(i for i, weight in enumerate(weights) if weight)
    last = starts[-1]
    if length < 1 or last + length > len(labels):
        raise ValueError('the requested windows extend outside the recorded labels')
    active_weights = tuple(weights[i] for i in starts)
    sums = [sum(weight * labels[i + t] for i, weight in zip(starts, active_weights))
            for t in range(length)]
    if any(c != sums[0] for c in sums):
        raise ValueError('the weighted column sums differ')
    denominator = 8**last
    scaled = sum(weight * 9**i * 8**(last-i) for i, weight in zip(starts, active_weights))
    bound = balance_bound(length, sums[0], sum(active_weights), denominator, scaled)
    return Witness(starts, length, sums[0], bound, active_weights)


def separation_margin(labels, difference_weights):
    """Minimum score of a window using weighted differences from its first bit."""
    if len(labels) <= len(difference_weights):
        raise ValueError('the separating score needs a full window')
    return min(sum(w * (labels[i + t] - labels[i])
                   for t, w in enumerate(difference_weights, start=1))
               for i in range(len(labels) - len(difference_weights)))


def verify(witness, labels, states):
    """Replay every column and the exact power transfer using the orbit states."""
    starts = witness.starts
    length = witness.length
    c = witness.column_sum
    if c is None:
        left, right = starts
        assert labels[left:left + length] == labels[right:right + length]
        before = states[right] - states[left]
        after = states[right + length] - states[left + length]
    else:
        weights = witness.weights or (1,) * len(starts)
        assert all(sum(w * labels[i + t] for i, w in zip(starts, weights)) == c
                   for t in range(length))
        before = c + sum(w * states[i] for i, w in zip(starts, weights))
        after = c + sum(w * states[i + length] for i, w in zip(starts, weights))
    assert before > 0 and before % 8**length == 0
    assert 8**length * after == 9**length * before
    assert states[0] >= witness.lower_bound


def read_recorded_path(pairs):
    """Return the labels and all boundary states of the archived minimum path."""
    table = Path(__file__).resolve().parents[1] / 'claude/studio/seeds/minimal-seeds.csv'
    with table.open() as stream:
        row = next((r for r in csv.DictReader(stream) if int(r['pairs']) == pairs), None)
    if row is None or pairs < 1:
        raise ValueError('choose a pair count from the recorded table')
    seed = int(row['least_w'])
    labels, endpoint = check_path(seed, pairs)
    assert ''.join(map(str, labels)) == row['labels'][:pairs]
    states = [seed]
    for bit in labels:
        states.append((9 * states[-1] + bit) // 8)
    assert states[-1] == endpoint
    return labels, states


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, default=60, help='table row and number of labels to use')
    parser.add_argument('--weights', help='comma-separated integer weights starting at position zero')
    parser.add_argument('--width', type=int, help='window length for --weights')
    args = parser.parse_args()
    if (args.weights is None) != (args.width is None):
        parser.error('use --weights and --width together')
    try:
        labels, states = read_recorded_path(args.pairs)
    except ValueError as err:
        parser.error(str(err))
    print(f'{args.pairs} labels, w0 = {states[0]}')
    for arity in range(2, min(4, args.pairs) + 1):
        witness = strongest_windows(labels, arity)
        verify(witness, labels, states)
        test = 'equal' if witness.column_sum is None else f'column sum {witness.column_sum}'
        print(f'{arity} windows at {witness.starts}, k = {witness.length}, '
              f'{test}, w0 >= {witness.lower_bound:,}')

    if args.weights is None and args.pairs != 60:
        return
    try:
        weights = WEIGHTS_60 if args.weights is None else tuple(map(int, args.weights.split(',')))
        width = 26 if args.width is None else args.width
        witness = weighted_window(labels, weights, width)
    except ValueError as err:
        parser.error(str(err))
    verify(witness, labels, states)
    print(f'{len(witness.starts)} weighted windows, total weight {sum(weights)}, '
          f'k = {width}, column sum {witness.column_sum}, w0 >= {witness.lower_bound:,}')
    if args.pairs == 60:
        margin = separation_margin(labels, SEPARATOR_60)
        assert margin == 1
        print(f'width 27 excluded: minimum separating score over all 34 starts = {margin}')


if __name__ == '__main__':
    main()
