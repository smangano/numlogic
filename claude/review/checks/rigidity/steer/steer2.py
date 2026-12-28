import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pairs')); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from steer import system, steerable, follows_all
from cols import column
for k in range(3, 11):
    names, nxt, _ = system(k); n = len(names); idx = {w: i for i, w in enumerate(names)}
    A = [i for i in range(n) if names[i][0] == 'A']; nA = [i for i in range(n) if names[i][0] != 'A']
    line = f"cut {k}: A-or-not reader follows every path: {follows_all([A, nA], names, nxt)}"
    if k <= 7:
        tot = ok = 0
        for m in range(1, 2 ** (n - 1)):
            bl = [[x for x in range(n) if m >> x & 1], [x for x in range(n) if not m >> x & 1]]; tot += 1; ok += follows_all(bl, names, nxt)
        line += f" | all two-block readers: {ok} of {tot} follow every path"
    else:
        random.seed(k); ok = 0
        for t in range(3000):
            m = random.randrange(1, 2 ** (n - 1)); ok += follows_all([[x for x in range(n) if m >> x & 1], [x for x in range(n) if not m >> x & 1]], names, nxt)
        line += f" | 3,000 random two-block readers: {ok} follow every path"
    res = []
    for m in range(1, n + 1):
        try: f = open(f'part_{k}_{m}.txt').read().split()
        except FileNotFoundError: continue
        trip = list(map(int, f[2:])); B = {}
        for i in range(0, len(trip), 3): B.setdefault(trip[i + 1], set()).add(idx[column(trip[i], k)])
        res.append((m, float(f[0]), follows_all([sorted(b) for b in B.values()], names, nxt)))
    if res:
        last = max([m for m, r, g in res if g], default=0)
        line += f" | cheapest m-state readers: all follow up to m = {min([m for m, r, g in res if not g], default=n+1) - 1}, last that follows m = {last}, first that does not: {[(m, round(r, 3)) for m, r, g in res if not g][:2]}"
    print(line, flush=True)
