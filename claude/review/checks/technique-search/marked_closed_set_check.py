"""Independent check of a marked closed set certificate on real orbits.
Shares only the table decoder and step with the search.
Usage: python3 -B marked_closed_set_check.py cert.json MAXWIDTH"""
import sys, json
sys.path.insert(0, "claude/machines")
from show import dec, step
cert = json.load(open(sys.argv[1])); N = int(sys.argv[2])
T = dec(cert["code"], 3); d = cert["delta"]; acc = [set(r) for r in cert["acc"]]; c = cert["c"]
def accepted(y, n):
    a = 0
    for i in range(n): a = d[a][(y >> i) & 1]
    return (y >> n) in acc[a]
bad = 0
for n in range(1, N + 1):
    # (1) every seed accepted, (2) closure on every accepted word with at most c cells above
    for y in range(1 << (n + c)) if n + c <= 20 else ():
        if accepted(y, n):
            z = step(T, 3, y)
            if z >> (n + c) or not accepted(z, n): bad += 1
        elif y < (1 << n): bad += 1
    for x in range(1 << n):
        y = x
        for _ in range(4 * n + 40):
            if not accepted(y, n): bad += 1; break
            y = step(T, 3, y)
print("violations", bad, "through seed width", N)
