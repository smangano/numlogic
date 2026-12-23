"""Table 40338 seen through the 13814 method: its locks, its two phases and the same defect counter.

Run from the repository root:  python3 claude/review/checks/locks_40338.py

Nothing here is a proof that 40338 always repeats.  The script checks, on finite ranges, the statements made
in notes/rewriting-and-locks.md about the sibling table:

  1  scanner_locks.py finds three phases (0, 21, 12) and six locks for 40338.
  2  40338 is the scanner of 13814 started in state C (rename 40338's states 0, 1, 2 to C, A, B), and after the
     two-cell base block its remainder is scanned from B and A in turn, by the same tick maps as 13814.
  3  Under the 13814 defect counter (start bit 1 where the scan starts in B, 0 where it starts in A) the two
     phase-keeping locks cost exactly 1 and the two phase-changing locks cost 0, and the counter bit they leave
     is the start bit of the phase they enter.
  4  The counter never rises on a tick of the two-phase remainder system (all remainders below 2^14).
  5  The value of the saved certificate arctic_cert_40338_locks.json differs from that counter by 0 or 1 on every
     word of up to 14 cells, at both phases.
  6  The two phase-changing locks stack into the word 101 110 101 110 ... (phase 21) or 110 101 110 101 ...
     (phase 12), and every frozen-type cell of it holds 1 (cell j is frozen-type when the scan of cell 0 starts
     in B and j is even, or starts in A and j is odd).  So k stacked locks put the lowest frozen-type zero at
     cell 3k or higher.
  7  The saved certificate is a function of the word, not of the number: one more high zero adds 0 or 1 to its
     value, because the search that found it had no padding rules.  Its conclusion survives on numbers: only two
     locks can need a zero that the word does not hold (01 under 010 at phase 21, 11 under 110 at phase 12), and
     both still pay what the certificate says they pay.
"""
import itertools
import json
import sys

sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
from scanner_locks import find
from arctic_check_13814 import rm, dot


def count_word(k, w):
    """The 13814 counter on a word with its zeros kept: a one toggles the bit, a zero costs the bit and sets it."""
    c = 0
    for ch in w:
        if ch == "0":
            c += k
            k = 1
        else:
            k = 1 - k
    return c, k


def main():
    # 1
    T, phases, locks = find(40338, K=8)
    names = ["".join(map(str, p)) for p in phases]
    found = {names[i]: [(format(p, f"0{k}b")[::-1], "".join(map(str, r))) for p, k, r in locks[ph]] for i, ph in enumerate(phases)}
    print("1. phases", names, "locks", found)
    assert names == ["0", "21", "12"]
    assert found == {"0": [("10", "21"), ("01", "12")], "21": [("010", "21"), ("101", "12")], "12": [("110", "21"), ("101", "12")]}

    # 2
    T13 = dec(13814, 3)
    rename = {0: 2, 1: 0, 2: 1}                      # 40338's state -> 13814's state (C, A, B)
    assert all((rename[T[s, b][0]], T[s, b][1]) == tuple(T13[rename[s], b]) for s in range(3) for b in range(2))
    F = lambda x: step(T13, 3, x)                    # tick of 13814: scan from A, drop the first output
    G = lambda x: F(x ^ 1)                           # the same scan started in B
    R = lambda x: step(T, 3, x)                      # tick of 40338
    n = 1 << 14
    for w in range(n):
        assert R(1 + 4 * w) == 2 + 4 * G(w) and R(2 + 4 * w) == 1 + 4 * F(w)
    print("2. 40338 is 13814 started in C; 1 + 4w -> 2 + 4G(w) and 2 + 4w -> 1 + 4F(w) for every w below 2^14")

    # 3   phase 21 starts in B (bit 1), phase 12 starts in A (bit 0)
    start = {"21": 1, "12": 0}
    for ph in ("21", "12"):
        for word, new in found[ph]:
            cost, bit = count_word(start[ph], word)
            assert bit == start[new] and cost == (1 if new == ph else 0)
            print(f"3. lock {word} at phase {ph} -> phase {new}: cost {cost}")

    # 4   one tick of the remainder: phase 21 applies G and enters 12, phase 12 applies F and enters 21
    rises = 0
    for w in range(n):
        word = lambda u: "".join(str((u >> j) & 1) for j in range(u.bit_length()))
        rises += count_word(0, word(G(w)))[0] > count_word(1, word(w))[0]
        rises += count_word(1, word(F(w)))[0] > count_word(0, word(w))[0]
    print(f"4. the counter rises on {rises} of {2 * n} remainder ticks")
    assert rises == 0

    # 5
    cert = json.load(open("claude/review/checks/arctic_cert_40338_locks.json"))
    seen = set()
    for i, ph in ((1, "21"), (2, "12")):
        for length in range(15):
            for t in itertools.product("01", repeat=length):
                row = cert["u"][i]
                for ch in t:
                    row = rm(row, cert["M"][ch])
                seen.add(dot(row, cert["v"]) - count_word(start[ph], t)[0])
    print("5. certificate value minus the counter, over all words of up to 14 cells:", sorted(seen))
    assert seen <= {0, 1}
    # 6
    change = {ph: next((w, new) for w, new in found[ph] if new != ph) for ph in ("21", "12")}
    for ph in ("21", "12"):
        cells, cur = "", ph
        while len(cells) < 60:
            w, cur = change[cur]; cells += w
        frozen = [cells[j] for j in range(len(cells)) if (j % 2 == 0) == (start[ph] == 1)]
        assert set(frozen) == {"1"}
        print(f"6. phase {ph}: stacked phase-changing locks spell {cells[:12]}..., and all {len(frozen)} frozen-type cells hold 1")

    # 7   high zeros
    def value(i, t):
        row = cert["u"][i]
        for ch in t:
            row = rm(row, cert["M"][ch])
        return dot(row, cert["v"])

    index = {"21": 1, "12": 2}
    gains = set()
    for i in index.values():
        for length in range(13):
            for t in itertools.product("01", repeat=length):
                gains.add(value(i, t + ("0",)) - value(i, t))
    assert gains == {0, 1}
    short = []
    for ph in ("21", "12"):
        for word, new in found[ph]:
            for k in range(len(word)):
                if set(word[k:]) == {"0"}:               # the word holds only the first k cells of the lock
                    before, after = value(index[ph], word[:k]), value(index[new], "")
                    assert after <= before - (1 if new == ph else 0)
                    short.append(f"{word[:k]} under {word} at phase {ph}: {before} -> {after}")
    assert len(short) == 2
    print(f"7. one more high zero adds {sorted(gains)} to the certificate value on words of up to 12 cells;")
    print(f"   locks that need a zero the word does not hold still pay: {'; '.join(short)}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
