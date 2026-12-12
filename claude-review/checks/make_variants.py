"""Generate two alternative encodings of the aligned-pair map  w -> ceil(9w/8),  w mod 8 in {0,7}.

V5 (binary / base 9):   a,b binary digits; p..x base-9 digits 0..8; c = leading 1; d = right end.
V3 (base 8 / base 9):   A..H base-8 digits 0..7; p..x base-9 digits 0..8; 1..7 = leading base-8 digit; d = right end.
Dynamic rules act only at the right end (->|); the others are value-preserving (->=).
"""
import sys
N9 = "pqrstuvwx"
O8 = "ABCDEFGH"
out = sys.argv[1]

# ---- V5 -------------------------------------------------------------------
r = ["aaad ->| pd", "bbbd ->| xd"]
for j in range(9):
    for bit, sym in ((0, "a"), (1, "b")):
        v = 9 * bit + j                      # 9*(2x+bit)+j = 2*(9x + v//2) + v%2
        r.append(f"{sym}{N9[j]} ->= {N9[v // 2]}{'ab'[v % 2]}")
for j in range(9):
    r.append(f"c{N9[j]} ->= c{bin(9 + j)[3:].replace('0', 'a').replace('1', 'b')}")
open(f"{out}/aligned-pairs-bin9.srs", "w").write("\n".join(r) + "\n")

# ---- V3 -------------------------------------------------------------------
r = ["Ad ->| pd", "Hd ->| xd"]
for i in range(8):
    for j in range(9):
        v = 9 * i + j                        # 9*(8x+i)+j = 8*(9x + v//8) + v%8
        r.append(f"{O8[i]}{N9[j]} ->= {N9[v // 8]}{O8[v % 8]}")
for lead in range(1, 8):
    for j in range(9):
        v = 9 * lead + j
        digs = []
        while v:
            digs.append(v % 8); v //= 8
        digs.reverse()
        r.append(f"{lead}{N9[j]} ->= {digs[0]}{''.join(O8[t] for t in digs[1:])}")
open(f"{out}/aligned-pairs-oct9.srs", "w").write("\n".join(r) + "\n")
print("wrote", out)
