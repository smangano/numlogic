"""replay.py - replay the 43 certificates of SmallMachineOriginal.lean (widths 5 to 47) with independent code.

Parses the literal `sample` table from the Lean source.  For each width: the stem from 0 reaches the stated endpoint
with the stated credit, the next word reaches the loop, the loop closes with positive weight, the last word returns
to 0, and enough laps give a closed walk at 0 of positive weight.  Uses only the edge rule written out below.

  python3 -B replay.py
"""
import re
from pathlib import Path

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def walk(k, x, ctrl):
    Q = 1 << k; w = 0
    for a in ctrl:
        assert not (a == 0 and x % 2 == 1 and 3 * x + 1 >= 2 * Q), "forbidden control"
        M = (T(x) + a * (Q // 2)) % Q
        w += x % 2 + M % 2 - 1; x = T(M) % Q
    return x, w

src = (Path(__file__).resolve().parent.parent.parent / "SmallMachineOriginal.lean").read_text()
rows = re.findall(r"\|\s*(\d+)\s*=>\s*⟨(.*?)⟩", src)
ok = 0
for k, body in rows:
    k = int(k); f = eval("[" + body + "]")
    stem, endpoint, credit, out, loopv, wout, loopc, wloop, home, whome = f
    x, w = walk(k, 0, stem); assert (x, w) == (endpoint, credit) and credit > 0 and endpoint > 0, k
    y, w1 = walk(k, x, out); assert (y, w1) == (loopv, wout), k
    z, w2 = walk(k, y, loopc); assert (z, w2) == (loopv, wloop) and wloop > 0, k
    e, w3 = walk(k, y, home); assert (e, w3) == (0, whome), k
    laps = max(0, (-(credit + wout + whome)) // wloop + 1)
    full = stem + out + loopc * laps + home
    end, tot = walk(k, 0, full); assert end == 0 and tot > 0, k
    ok += 1
    print("k=%d  stem %d pairs (%+d), out %d (%+d), loop %d (%+d), home %d (%+d), laps %d: closed walk of %d pairs, weight %+d" % (k, len(stem), credit, len(out), wout, len(loopc), wloop, len(home), whome, laps, len(full), tot))
print("replayed", ok, "certificates, widths", rows[0][0], "to", rows[-1][0])

# Widths 48 and 49, from SmallMachineSharedLoop.lean: entry 4 of its `sample` table gives a path from 0 to the
# two-pair loop at (9Q-38)/11 and a path back, at Q = 2^48.  The width-49 walk is obtained by the pairing of
# paper/switch-shared.md (control b = a xor the wrap bit of the middle) and then replayed from scratch.
src2 = (Path(__file__).resolve().parent.parent.parent / "SmallMachineSharedLoop.lean").read_text()
rows2 = dict(re.findall(r"\|\s*(\d+)\s*=>\s*⟨(.*?)⟩", src2))
into, u, back, v = eval("[" + rows2["4"] + "]")
k = 48; Q = 1 << k; base = (9 * Q - 38) // 11
x, w = walk(k, 0, into); assert (x, w) == (base, u)
lap = None
for c in ([0, 0], [0, 1], [1, 0], [1, 1]):
    try:
        y, wl = walk(k, base, c)
    except AssertionError: continue
    if y == base and wl > 0: lap = c; gain = wl
assert lap is not None
e, w3 = walk(k, base, back); assert (e, w3) == (0, v)
laps = (-(u + v)) // gain + 1
full = into + lap * laps + back
end, tot = walk(k, 0, full); assert end == 0 and tot > 0
print("k=48  out %d (%+d), loop %s (%+d), home %d (%+d), laps %d: closed walk of %d pairs, weight %+d" % (len(into), u, lap, gain, len(back), v, laps, len(full), tot))
m = 0; high = []
for a in full:
    b = a ^ (T(m) // Q); high.append(b)
    M = (T(m) + b * Q) % (2 * Q); m = T(M) % (2 * Q)
end, tot49 = walk(49, 0, high); assert end == 0 and tot49 > 0
print("k=49  paired walk of %d pairs, weight %+d" % (len(high), tot49))
