"""Direct control for PR 120: how many reader states does the obvious construction need to exclude the one published word GSSGGG?

For a word w = w1..w6 let E_k = { x : the moves of x at the next 7-k ticks are w_k..w_6 }.  E_6 is read off the move, and
E_k = {move = w_k} intersected with the preimage of E_{k+1}.  A reader whose label is (move, x in E_5, x in E_4, x in E_3, x in E_2)
excludes w from its one-step graph as soon as E_1 is empty: along any graph path spelling w every vertex is inside its E_k
(induction from the last vertex, using one real witness per edge), so the first vertex would lie in E_1.
The script (1) searches all x below 2^LIM for a realization of w, (2) counts the states of the minimal Moore reader for that
label by distinct residuals: low parts u (up to U bits) are told apart by the labels of u + v * 2^|u| over all high parts v
(up to V bits). The count is a lower bound that stops growing once U and V are large enough.
Only the word published in PR 120 is examined.  Run: python3 claude/review/checks/oel-groupings/word_reader.py"""
import sys
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
W = [1, -2, -2, 1, 1, 1]
def moves(x, n):
    out = []
    for _ in range(n):
        y = F(x); out.append(y.bit_length() - x.bit_length()); x = y
    return out
LIM = 20 if len(sys.argv) < 2 else int(sys.argv[1]); hit = None
for x in range(1, 1 << LIM):
    if F(x).bit_length() - x.bit_length() == 1 and moves(x, 6) == W: hit = x; break
print(f"realization of GSSGGG among x < 2^{LIM}:", hit)
def label(x):
    m = moves(x, 5)
    return (m[0],) + tuple(m[:7 - k] == W[k - 1:] for k in (5, 4, 3, 2))        # E_5 needs 2 moves, ..., E_2 needs 5
for U, V in ((6, 8), (7, 9), (8, 9), (8, 10), (9, 10), (10, 10), (11, 10)):
    sigs = set()
    for lu in range(U + 1):
        for u in range(1 << lu):
            sig = []
            for lv in range(V + 1):
                for v in range(1 << lv):
                    if lv and not (v >> (lv - 1)) & 1: continue                    # high part ends in a one (canonical), or is empty
                    x = u | (v << lu)
                    sig.append(label(x) if (lv or lu == 0 or (u >> (lu - 1)) & 1) else "invalid")
            sigs.add(tuple(sig))
    print(f"low parts up to {U} bits, high parts up to {V} bits: distinct residuals {len(sigs)}", flush=True)
