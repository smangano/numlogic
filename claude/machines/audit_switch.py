"""Run with python3 -B claude/machines/audit_switch.py and pinned Lean."""

import subprocess
import sys
from fractions import Fraction

from audit_alternative import build, require, ROOT, LEAN
from switch_cycles import classify, rational_word, replay, tick, words


def check_proofs():
    modules = """Slow Pump Regular Toy ToyMinimal Five FiveArithmetic
        Switch Columns Decision Lift LiftWidth Cert Short""".split()
    theorems = ['SmallMachineSwitch.' + t for t in
                ('first', 'low_bits', 'below', 'seven', 'finite_observations')]
    theorems += ['SmallMachineColumns.' + t for t in """
        odd_realized start_iff tail_iff column_test finite_test
        realization_periodic infinitely_many_switches required of_follows
        reject1100 reject11100 reject11010 reject111000 reject110100 reject101100
        reject1111000 reject1101100 reject1011100 reject1101010 exact_seven
    """.split()]
    theorems += ['SmallMachineLift.' + t for t in """
        step_iff congruent criterion periodic infinitely_many_iff progression
        seven_lifts eight_lifts eight_above half_odd contraction fifth_never
    """.split()]
    cert = subprocess.check_output(
        [sys.executable, '-B', 'claude/machines/switch_certificates.py'], cwd=ROOT)
    require(cert == (LEAN / 'SmallMachineShort.lean').read_bytes(), 'stale certificates')
    build(modules, theorems, ('Short', 'LiftWidth'))


def test_cycle(word, result, limit=12):
    """Test retention of rational low bits and periodic extension of every hit."""
    require(rational_word(result.start, len(word)) == word, 'rational period')
    require(classify(word, fast=False) == result, 'width test disagrees')
    for item in result.lifts:
        for j in ([0, 1] if item.stride else [0]):
            k = item.k + j*item.stride
            replay(word, item, j)
            y = result.start
            x = item.seed(j)
            for bit in word:
                require((y.denominator*x-y.numerator) % (1 << (k+1)) == 0,
                        ('low bits', word, k))
                x = tick(x, k)
                y = (3*y+1)/2 if bit == '1' else y/2
    # Compare every phase with an independent lift of the ordinary rational
    # residue by a few high bits. Keep this exhaustive check small.
    if len(word) <= 7:
        s = word.count('1')
        width = s + 2*(s & -s) if len(word) == 2*s else s
        a, d = result.start.numerator, result.start.denominator
        for k in range(1, limit+1):
            q = 1 << k
            low = a*pow(d, -1, q) % q
            found = []
            for h in range(1 << width):
                x = start = low + q*h
                for b in word:
                    if x % 2 != int(b):
                        break
                    x = tick(x, k)
                else:
                    if x == start:
                        found.append(x)
            wanted = []
            for item in result.lifts:
                if k == item.k or (item.stride and k > item.k and (k-item.k) % item.stride == 0):
                    wanted.append(item.seed((k-item.k)//(item.stride or 1)))
            require(found == wanted, (word, k, found, wanted))


def test_words():
    require(sys.flags.optimize == 0, 'run with assertions enabled')
    total = recurring = 0
    for p in range(2, 13):
        for word in words(p):
            s = word.count('1')
            if p > 2*s or 3**s >= 1 << p:
                continue
            result = classify(word)
            test_cycle(word, result)
            total += 1
            recurring += bool(result.recurring)
    print(f'Checked all {total} eligible patterns through period 12, {recurring} recurring.')
    require(classify('1110100').start == Fraction(73, 47), 'seven')
    require([(x.k, x.stride) for x in classify('11110000').lifts] ==
            [(8, 12), (12, 12), (13, 12)], 'eight')
    require(not classify('1', fast=False).lifts, 'negative rational')
    require(not classify('100', fast=False).lifts, 'too few odd inputs')


if __name__ == '__main__':
    check_proofs()
    test_words()
