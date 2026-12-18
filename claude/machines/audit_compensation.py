"""Check the signed correction term by replay and rebuild the Lean proofs.

Run from the repository root with python3 -B claude/machines/audit_compensation.py.
See notes/switch-compensation.md for the --passing files.
"""
import argparse
from fractions import Fraction

from audit_alternative import build
from audit_home import MODULES as DEPS
from audit_single import Graph
from switch_single import T, parity

CHECKS = {
    "Top": "blank",
    "OddBudget": "free",
    "AffineCycle": "compose single pairs edge walk cycle positive cyclePositive ordinary displacement",
    "OrdinaryBound": """residue cost excess cap interval compensation sixSlope sixMoves
        recover recoverEven allWords""",
    "AffineExample": "fork choice balance repeatA escapes",
    "Injection": "entrance scale product tradeoff",
}
MODULES = DEPS + ["Thin", "Single", "SingleTime", "Delayed", "ReturnDigits",
                  "ReturnFork", "ReturnSieve", "ReturnWord"] + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def evaluate(k, start, word):
    """Separate the positive and negative coefficients tick by tick."""
    g = Graph(k)
    ordinary = controls = wraps = odd = 0
    scale = 1
    x = start
    for letter in word:
        assert g.survives(x)
        alt = int(letter == "B")
        prev = x
        for i in range(g.length-alt):
            a = max(g.guard(x), parity(x, k)[1] % 2) ^ (alt if not i else 0)
            assert g.guard(x) <= a <= 1
            for wire in (a, 0):
                p = x % 2
                odd += p
                c, x = divmod(T(x) + wire*(g.Q//2), g.Q)
                ordinary = 3**p*ordinary + p*scale
                controls = 3**p*controls + wire*scale
                wraps = 3**p*wraps + 2*c*scale
                scale *= 2
                assert scale*x == 3**odd*start + ordinary + g.Q*(controls-wraps)
        assert x == g.move(prev, alt)
    if g.survives(x):
        if k >= 32:
            assert 0 < ordinary < 3*(scale - 3**odd)
        if k >= 54 and len(word) >= 6:
            a = g.Q*(controls-wraps)
            assert scale*(x-4) < a <= scale*x and a > 0
            assert a//(8*scale) == x//8
    return x, scale.bit_length()-1, odd, ordinary, controls, wraps


def replay():
    x = 2961864581021047958
    y = 11845674966493524422
    assert evaluate(67, x, "A") == (x, 68, 20, 34950188247512382730,
                                    42864018731411009509, 36940289569438894664)
    assert evaluate(67, x, "B")[0] == y
    g = Graph(67)
    assert g.survives(y)
    assert all(not g.survives(g.move(y, a)) for a in (0, 1))
    for k, z in [(70, 314649945869779520782), (90, 309715541224408312661403822)]:
        for n in (6, 11):
            assert evaluate(k, z, "B"*n)[0] == z
            assert Graph(k).survives(evaluate(k, z, "B"*n+"A")[0])
            assert evaluate(67, x, "A"*n+"B")[0] == y
    print("Replayed signed corrections at widths 67, 70 and 90.", flush=True)


def small_widths(path, size, top, count, expected):
    """Replay every enumerated passing word, including the final test."""
    seen = set()
    largest = Fraction()
    with open(path) as stream:
        for row in stream:
            width, start, word, end = row.split()
            k, x, y = int(width), int(start), int(end)
            assert 5 <= k <= top and len(word) == size and set(word) <= set("AB")
            assert (k, x, word) not in seen
            seen.add((k, x, word))
            r, p, s, c, controls, wraps = evaluate(k, x, word)
            assert r == y and Graph(k).survives(y)
            if size == 1:
                # F(3) < 3 ensures F([0,Q]) is contained in [0,Q].
                value = Fraction(3*3**s+c, 2**p)
                assert value < 3
            else:
                # Test the suffix at Q so the bound works after any prefix.
                value = Fraction(2**k*3**s+c, 2**p)
                assert value < 4
                assert controls > wraps and y % 8 in (6, 7)
                assert (2**k*(controls-wraps))//(8*2**p) == y//8
            largest = max(largest, value)
    assert (len(seen), largest) == (count, expected)
    print(f"Widths 5 to {top}, {count} words of length {size}, maximum {largest}.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The arithmetic checks require assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--passing", nargs=2, metavar=("ONE", "SIX"))
    args = parser.parse_args()
    replay()
    if args.passing:
        small_widths(args.passing[0], 1, 31, 1745, Fraction(557, 256))
        small_widths(args.passing[1], 6, 53, 734, Fraction(288420865848685, 2**47))
    else:
        build(MODULES, THEOREMS, tuple(CHECKS))
