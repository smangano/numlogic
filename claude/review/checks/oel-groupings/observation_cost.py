"""Design check for the 1494 grouping protocol (PR 118): how many reader states does the FIXED observation cost?
The protocol charges all joint reader states, including the supplied move m(x) = width(F(x)) - width(x) and the mark for
words ending in a high zero. This builds that reader alone (low bit first), checks its output against the real tick for all
x < 2^14, and minimizes it as a Moore machine. No grouping is searched and no move word is examined.
Run: python3 claude/review/checks/oel-groupings/observation_cost.py"""
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
# reader state: (scanner state before the last bit read, last bit), plus the root
states = ["root"] + [(q, b) for q in range(3) for b in (0, 1)]
def step(s, b):
    q = 0 if s == "root" else NX[s[0]][s[1]]
    return (q, b)
def label(s):
    if s == "root": return "Z"                       # the empty word is zero
    q, b = s
    if b == 0: return "invalid"                      # a nonempty word ending in a high zero
    return "G" if q == 0 else "S"
def run(x):
    s = "root"
    while x: s = step(s, x & 1); x >>= 1
    return s
bad = 0
for x in range(1 << 14):
    d = F(x).bit_length() - x.bit_length(); want = {1: "G", -2: "S", 0: "Z"}.get(d, "?")
    if label(run(x)) != want: bad += 1
print("inputs below 2^14 where the reader's label differs from the real move:", bad)
reach = {"root"}; todo = ["root"]
while todo:
    s = todo.pop()
    for b in (0, 1):
        t = step(s, b)
        if t not in reach: reach.add(t); todo.append(t)
part = {s: label(s) for s in reach}
while True:
    sig = {s: (part[s], part[step(s, 0)], part[step(s, 1)]) for s in reach}
    ids = {v: i for i, v in enumerate(sorted(set(sig.values()), key=str))}
    new = {s: ids[sig[s]] for s in reach}
    if len(set(new.values())) == len(set(part.values())): break
    part = new
print("reachable states", len(reach), "| states after Moore minimization:", len(set(part.values())))
