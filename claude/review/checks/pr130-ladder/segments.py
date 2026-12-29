"""Independent check of PR 130's witness on 1494 (written from the table; uses none of Codex's code).
Seed 0x1e6da0363a6e6ec. Prints, for the cuts at ticks 33, 43, 47, 51: widths, the moves of each segment, the least width
after the first G of the segment, the next move; the number of leading bits shared by the rows at ticks 33 and 51; and the
number of shared states of the time column at the cut just above each row's top (state entering position n - t at tick t).
Run: python3 claude/review/checks/pr130-ladder/segments.py"""
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
def enter(x, pos):
    q = 0
    for j in range(pos): q = NX[q][(x >> j) & 1]
    return q
def column(r, L):
    n = r.bit_length(); out = []
    for t in range(min(L, n + 1)):
        out.append("ABC"[enter(r, n - t)]); r = F(r)
    return ''.join(out)
rows = [0x1e6da0363a6e6ec]
for t in range(56): rows.append(F(rows[-1]))
w = [r.bit_length() for r in rows]
mv = ''.join('G' if w[t + 1] - w[t] == 1 else 'S' if w[t + 1] - w[t] == -2 else '?' for t in range(55))
for a, b in ((33, 43), (43, 47), (47, 51)):
    print(a, b, "widths", w[a], w[b], "moves", mv[a:b], "least width after the first G:", min(w[a + 1:b + 1]), "next move", mv[b])
r1, r2 = rows[33], rows[51]; top = 0
while top < 60 and (r1 >> (w[33] - 1 - top)) & 1 == (r2 >> (w[51] - 1 - top)) & 1: top += 1
c1, c2 = column(r1, 60), column(r2, 60); k = 0
while k < min(len(c1), len(c2)) and c1[k] == c2[k]: k += 1
print("leading bits in common:", top, "| column states in common:", k, c1[:k])
