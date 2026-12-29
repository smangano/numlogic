"""Control for the D2 design (PR 135): are the four D1 "mechanisms" A-D just the
complete window language of each table, with no search and no invented concept?

For a table, the realized window set W = {(x_j, x_j+1, x_j+2, y_j, y_j+1)} over all
positions j >= 0 and all states reachable before position j (inputs are eventually-zero
streams; y_j is the emission while reading x_j+1, since the first emission is dropped).
W is computed by one reachability pass. Every sliding law about this 3x2 window is
exactly "this tuple is not in W". Then test the reference conditions of D2-BENCHMARKS.md:
A (four rows), B, C (product of two tables, positions j >= 1), D is anchored at the
start and is a finite table of odd residues.
Run from the diagnostic directory (reads tables.json only).
"""
import json, itertools
T = json.load(open('tables.json'))
def reach(rows, start=0):
    seen = {start}; todo = [start]
    for q in todo:
        for b in (0, 1):
            n = rows[2*q+b][0]
            if n not in seen: seen.add(n); todo.append(n)
    return seen
def W(rows):
    out = set()
    for q in reach(rows):
        for a, b, c in itertools.product((0, 1), repeat=3):
            q1, _ = rows[2*q+a]; q2, y0 = rows[2*q1+b]; q3, y1 = rows[2*q2+c]
            out.add((a, b, c, y0, y1))
    return out
Ws = [W(r) for r in T]
A1 = [t for t in range(10) if all(y0 <= b for a, b, c, y0, y1 in Ws[t])]
A2 = [t for t in range(10) if all(b <= y0 for a, b, c, y0, y1 in Ws[t])]
# x_j = x_j+1 = 0 -> y_j = 0 : in window terms a = b = 0 -> y0 = 0
A3 = [t for t in range(10) if all(y0 == 0 for a, b, c, y0, y1 in Ws[t] if a == 0 and b == 0)]
A4 = [t for t in range(10) if all(y0 or y1 for a, b, c, y0, y1 in Ws[t] if a == 1 and b == 0 and c == 0)]
B  = [t for t in range(10) if all(y0 or y1 for a, b, c, y0, y1 in Ws[t] if c == 1)]
print("window sizes (of 32 tuples):", [len(w) for w in Ws])
print("A row 1  y_j <= x_j+1 holds on:", A1, " (reference: 0 1 2 4 6 8)")
print("A row 2  x_j+1 <= y_j holds on:", A2, " (reference: 5 7 9)")
print("A row 3  00 -> y_j = 0 holds on:", A3, " (reference: all except 3)")
print("A row 4  100 -> y_j or y_j+1 on:", A4, " (reference: 3)")
print("B        x_j+2 = 1 -> y_j or y_j+1 on:", B, " (reference: 0 1 4)")
def agree_from(i, k, skip):
    """y_j = z_j for all j >= skip, tables i and k on the same input: product reachability."""
    ri, rk = T[i], T[k]; seen = {(0, 0, 0)}; todo = [(0, 0, 0)]
    for p, q, n in todo:
        for b in (0, 1):
            (p2, u), (q2, v) = ri[2*p+b], rk[2*q+b]
            if n >= skip + 1 and u != v: return False      # emission at input position n is y_{n-1}
            s = (p2, q2, min(n + 1, skip + 2))
            if s not in seen: seen.add(s); todo.append(s)
    return True
pairs = [(i, k) for i in range(10) for k in range(i) if agree_from(i, k, 1)]
print("C        y_j = z_j for all j >= 1, all table pairs:", pairs, " (reference: (6,2) (8,2))")
print("         pairs agreeing from j >= 0:", [(i, k) for i in range(10) for k in range(i) if agree_from(i, k, 0)],
      "| from j >= 2 only:", [(i, k) for i in range(10) for k in range(i) if agree_from(i, k, 2) and not agree_from(i, k, 1)])
