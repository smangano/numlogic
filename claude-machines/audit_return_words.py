"""Rebuild the return-map proofs and independently check the numerical tests.

python3 -B claude-machines/audit_return_words.py
python3 -B claude-machines/audit_return_words.py --replay /tmp/words.txt
Generate words.txt by running switch_encounters 5 54 --words 10.
"""
from itertools import product
from pathlib import Path
import sys

from audit_alternative import build
from audit_home import MODULES as DEPS
from audit_single import Graph
from switch_single import T

CHECKS = {
    "ReturnDigits": "sparse",
    "ReturnFork": """odd_rule read_low profile side endpoints correction
        common_bits signal even_arms odd_arms""",
    "ReturnSieve": "odd_size odd_sieve even_sieve actual odd_escape",
    "ReturnEven": "boundary seventy collapse even_escape",
    "ReturnWord": """alive follow alternate step append remains closed_avoids
        locked simultaneous equivalent sufficient""",
    "ReturnExamples": "depth repeat_short fiftyEight seventy ninety no_last_switch",
}
MODULES = DEPS + ["Thin", "Single", "SingleTime", "Delayed"] + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def verify_sieve(g, x):
    if not g.survives(x):
        return
    a, b = g.move(x, 0), g.move(x, 1)
    if not g.survives(a) or not g.survives(b):
        return
    z = T(x) % (g.Q//2)
    h = T(T(z))
    m = 0
    for _ in range(g.k-3):
        m += h % 2
        h = T(h)
    low = 3*z+1 < g.Q//2
    assert low or 9*z+5 >= 4*g.Q
    if g.k % 2:
        assert h % 48 == ((23, 47, 47, 23)[m % 4] if low else (2, 8)[m % 2])
        assert m >= (3 if low else 4)
    else:
        assert h % 24 == ((17, 23)[m % 2] if low else 2)
        assert m >= 2


def check():
    for k in range(5, 19):
        g = Graph(k)
        for x in range(g.Q):
            if g.encounter(x):
                verify_sieve(g, x)
    for k in range(10, 301, 6):
        g = Graph(k)
        x, rem = divmod(17*g.Q-20, 18)
        assert not rem and g.survives(x) and g.move(x, 1) == 70 and not g.survives(70)
    g = Graph(58)
    x = 23086324494543814
    assert g.survives(x) and not g.survives(g.move(x, 1))
    for letter in "AAAAAAB":
        x = g.move(x, int(letter == "B"))
        assert g.survives(x)
    assert x == 68217669304338278
    for k, x in [(70, 314649945869779520782), (90, 309715541224408312661403822)]:
        g = Graph(k)
        y = g.move(x, 0)
        assert g.survives(x) and g.move(x, 1) == x and g.survives(y)
        assert not g.survives(g.move(y, 0)) and not g.survives(g.move(y, 1))
    print("Checked small widths, the returns to 70 and the two delayed exits.")


def verify_words(path):
    counts = {}
    for line in Path(path).read_text().splitlines():
        word, number, k, x = line.split()
        number, k, x = map(int, (number, k, x))
        word = "" if word == "-" else word
        assert word not in counts
        counts[word] = number
        if not number:
            assert k == x == 0
            continue
        assert 5 <= k <= 54 and 0 <= x < 2**k
        g = Graph(k)
        assert g.survives(x)
        for letter in word:
            x = g.move(x, int(letter == "B"))
            assert g.survives(x)
    assert set(counts) == {"".join(w) for n in range(11) for w in product("AB", repeat=n)}
    assert counts[""] == 27344297
    assert all(0 <= count <= counts[w[:-1]] for w, count in counts.items())
    assert all(count for w, count in counts.items() if len(w) <= 6)
    assert sum(not count for w, count in counts.items() if len(w) == 7) == 66
    assert counts["AAAAAAB"] == counts["BBBBBBA"] == 0
    print("Replayed all printed word witnesses, including all 64 words of length six.")


if __name__ == "__main__":
    args = sys.argv[1:]
    if not __debug__ or (args and (len(args) != 2 or args[0] != "--replay")):
        raise SystemExit("Use python3 -B claude-machines/audit_return_words.py [--replay FILE]")
    check()
    if args:
        verify_words(args[1])
    else:
        build(MODULES, THEOREMS, tuple(CHECKS))
