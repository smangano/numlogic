"""Check the return proofs and replay every explicit certificate from Lean.

Run from the repo root with python3 -B claude/machines/audit_close.py.
Use --replay for the quick independent check without a Lean rebuild.
"""

import ast
import re
import sys

from audit_alternative import ROOT, build, LEAN
from audit_returns import MODULES as DEPS
from switch_close import close
from switch_credit import find, program, replay

CHECKS = {
    "Repay": """amplify component_iff split blocks_of_affordable
        Protected.initial protected_of_funded direct""",
    "Closed": "audit verified affordable blocks funding nonnegative",
    "Six": "no_strict stem all_endpoints",
    "Reserve": """shift_bit shift pair_parity paid forced_le bounds account cost
        legal free_gain budget no_loss zero sufficient""",
    "Launch133": "row24 attainable",
    "Overdraft": "period no_funds signature overdraft family",
    "Reverse": "backward unwired lower_half two_odd",
}
MODULES = DEPS + """Launch Burst Recursive Program Place Guard Spacing Stream
LongOdd After Prelude Surplus""".split() + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def witnesses():
    data = (LEAN / "SmallMachineClosed.lean").read_text()
    rows = re.findall(r"^  \| (\d+) => ⟨(.*?)⟩$", data, flags=re.MULTILINE)
    assert [int(i) for i, _ in rows] == list(range(5, 46))
    for index, row in rows:
        k, stem, old, new, tail, u, v, credit, gain = ast.literal_eval(row)
        assert k == int(index) and tuple(stem+old) == program(k)
        assert len(old) == len(new) == k//2
        z, a = replay(k, stem+old)
        y, b = replay(k, stem+new)
        assert (z, y) == (u, v) and a == b
        assert sum(b)-len(stem+new) == credit == 1
        end, c = replay(k, tail, y)
        assert end == 0 and sum(c)-len(tail) == gain >= 0
        balance = credit
        minimum = balance
        for i in range(0, len(c), 2):
            balance += c[i]+c[i+1]-1
            minimum = min(minimum, balance)
        assert minimum >= 0 and balance > 0
        if k in (5, 6, 23, 31, 36, 43, 45):
            print(f"k={k}, open length {len(stem+new)}, endpoint {v}, "
                  f"return length {len(tail)}, minimum {minimum}, final +{balance}")
    print(f"Replayed {len(rows)} certificates, including the original programs.")


def progression():
    # For k=133+2^22 n, find only uses d mod 2^(2j-1) for j through 10.
    # No new high digits can change which row the deterministic scan selects.
    d = pow(3, 133-6, 1 << 24)
    assert pow(3, 1 << 22, 1 << 24) == 1
    assert all(find(1, j, d) is None for j in range(5, 10))
    prefix = find(1, 10, d)
    assert prefix == tuple(map(int, '0011011110'))
    k = 133
    word = program(k)
    assert word[:-66] == (1, 0) + (1,)*64 + prefix
    y, bits = replay(k, word)
    assert sum(bits)-len(word) == 1 and y % 32 == 16
    # Altering the fixed ten controls changes the problem. A second winning
    # prefix at k=133 avoids this immediate loss for at least two pairs.
    other = word[:66] + tuple(map(int, '111101101010')) + (1,)*64
    v, new = replay(k, other)
    assert len(other) == len(word) and sum(new)-len(other) == 1
    assert replay(k, (1, 1), v)[1] == [0, 1, 1, 1]
    print("Confirmed the width-133 prefix and its 2^22 period in the selection test.")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--replay"]):
        raise SystemExit("Use python3 -B claude/machines/audit_close.py [--replay]")
    if not sys.argv[1:]:
        build(MODULES, THEOREMS, ("Six", "Overdraft", "Reverse"))
    witnesses()
    progression()
    # This search optimizes final weight feasibility without imposing a floor.
    for k in range(5, 26):
        close(k)
    print("Independent search and replay succeeded for k=5..25.")
