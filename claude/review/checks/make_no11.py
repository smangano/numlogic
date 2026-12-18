"""Rewriting systems for the aligned-pair map with consecutive label-1 pairs forbidden.

N1: binary/ternary digits, coordinate w, leading 1 = c, end markers d (previous label 0) and z (previous label 1).
N2: ChatGPT's encoding from CollatzPairMatrixSearch.py: coordinate u = w - 3, base-8 digits A..H,
    base-9 digits p..x, left marker L = 0, end markers y (previous label 0) and z (previous label 1).
"""
import sys
out = sys.argv[1]
aux_bt = ["ae ->= ea", "af ->= eb", "ag ->= fa", "be ->= fb", "bf ->= ga", "bg ->= gb",
          "ce ->= cb", "cf ->= caa", "cg ->= cab"]
n1 = ["aaad ->| eed", "aaaz ->| eed", "bbbd ->| ggz"] + aux_bt
open(f"{out}/no11-bin3.srs", "w").write("\n".join(n1) + "\n")

O8, N9 = "ABCDEFGH", "pqrstuvwx"
n2 = [f"{O8[4]}y ->| {N9[5]}z", f"{O8[5]}y ->| {N9[6]}y", f"{O8[5]}z ->| {N9[6]}y"]
for i in range(8):
    for j in range(9):
        q, r = divmod(9 * i + j, 8)
        n2.append(f"{O8[i]}{N9[j]} ->= {N9[q]}{O8[r]}")
for j in range(9):
    n2.append(f"L{N9[j]} ->= L{O8[1] + O8[0] if j == 8 else O8[j]}")
open(f"{out}/no11-oct9-u.srs", "w").write("\n".join(n2) + "\n")
print(len(n1), len(n2))
