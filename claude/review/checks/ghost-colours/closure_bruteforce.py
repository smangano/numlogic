# Independent check of closure.py on short tapes: list every tape of the window language Inv_m up to a given width
# and apply the Python scanner directly.  usage: closure_bruteforce.py START m WIDTH
import sys, json
from gcore import step
start, m, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
FAC = {int(k): set(v) for k, v in json.load(open(f'fac_{start}.json')).items()}
def inlang(t):
    s = '^' + t + '$'
    if len(s) <= m: return s in FAC[len(s)]
    return all(s[i:i + m] in FAC[m] for i in range(len(s) - m + 1))
def okprefix(u):
    s = '^' + u; w = s[-m:]
    return w in FAC[len(w)]
count = 0; bad = None
stack = ['']
while stack:
    u = stack.pop()
    if (u == '' or u[-1] == '1') and inlang(u):
        count += 1
        v = step(start, u)
        if not inlang(v) and bad is None: bad = (u, v)
    if len(u) < W:
        for ch in '1.:':
            if okprefix(u + ch): stack.append(u + ch)
print(f"start {start} m={m}: {count} tapes of Inv_{m} up to width {W};", "every image is in the language" if bad is None else f"NOT closed: {bad[0]} -> {bad[1]}")
