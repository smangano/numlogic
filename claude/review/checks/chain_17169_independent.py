"""Independent recomputation of PR 19's compiled step (board 2026-12-20 18:55 UTC).

PR 19 proves that 17169 has exactly two cycles.  Everything is kernel-checked
except `layers_checked : chain 10 = some lastReader`, evaluated by
native_decide.  This script recomputes that chain with its own code:

  * the kernel-checked first reader E1 is parsed from the Lean data file
    (lean/SmallMachine17169First.lean in a PR 19 checkout);
  * F is a 3-state transducer derived here from the scalar recurrence
    F(4n)=F(4n+3)=2F(2n), F(4n+1)=F(4n+2)=4F(n)+3 (not Codex's feed/scan);
  * E_{m+1} = {y : E1 accepts y and E_m accepts F(F(y))}, built as a product
    DFA reading y low bit first, then minimized by Moore refinement;
  * after ten steps the language is compared, by a DFA equivalence check,
    with the seven values {0,15,27,30,54,60,108}.

Usage:  python3 -B claude/review/checks/chain_17169_independent.py /path/to/PR19/lean/SmallMachine17169First.lean
"""
import re
import sys
from collections import deque

sys.path.insert(0, "claude/review/checks")
from score_17169_check import F as F_scalar  # noqa: E402

SEVEN = (0, 15, 27, 30, 54, 60, 108)

# ---- F as a transducer, low bit first.  States: 0 = nothing pending,
# 1 = pending virtual bit 0, 2 = pending bit 1.  Pairs (a, b) of the current
# low bit a and the next bit b: equal -> emit 0 and keep a virtual 0
# (4n -> 2n and 4n+3 -> 2n); unequal -> emit 1, 1 and consume both
# (4n+1, 4n+2 -> 4F(n)+3).  At the end a pending 1 is F(1) = 3.


def f_step(s, b):
    if s == 0:
        return (2 if b else 1), ()
    a = 1 if s == 2 else 0
    if a == b:
        return 1, (0,)
    return 0, (1, 1)


def f_flush(s):
    return (1, 1) if s == 2 else ()


def f_apply(x):
    s, out = 0, []
    while x:
        x, b = divmod(x, 2)
        s, o = f_step(s, b)
        out.extend(o)
    out.extend(f_flush(s))
    return sum(b << i for i, b in enumerate(out))


def ff_feed(s1, s2, bits):
    """Feed bits through F then F; return new states and output bits."""
    out = []
    for b in bits:
        s1, o1 = f_step(s1, b)
        for c in o1:
            s2, o2 = f_step(s2, c)
            out.extend(o2)
    return s1, s2, out


def ff_flush(s1, s2):
    """End of input: F's pending output goes straight into the second F."""
    out = []
    for c in f_flush(s1):
        s2, o2 = f_step(s2, c)
        out.extend(o2)
    return out + list(f_flush(s2))


def parse_first(path):
    text = open(path).read()
    body = text[text.index("def first"):text.index("]⟩")]
    rows = re.findall(r"\((\d+),\s*(\d+),\s*(true|false)\)", body)
    return [(int(a), int(b), c == "true") for a, b, c in rows]


def run(d, q, bits):
    for b in bits:
        q = d[q][b]
    return q


def read(d, x):
    q = 0
    while x:
        x, b = divmod(x, 2)
        q = d[q][b]
    return d[q][2]


def minimize(rows):
    """Moore refinement; returns minimal rows with state 0 initial."""
    cls = [int(ok) for _, _, ok in rows]
    n = len(set(cls))
    while True:
        sig = {}
        new = [sig.setdefault((cls[i], cls[a], cls[b]), len(sig)) for i, (a, b, _) in enumerate(rows)]
        if len(sig) == n:
            break
        cls, n = new, len(sig)
    # renumber in BFS order from the initial state
    order, ids = [cls[0]], {cls[0]: 0}
    rep = {}
    for i, c in enumerate(cls):
        rep.setdefault(c, i)
    out = []
    k = 0
    while k < len(order):
        c = order[k]
        a, b, ok = rows[rep[c]]
        for t in (cls[a], cls[b]):
            if t not in ids:
                ids[t] = len(order)
                order.append(t)
        out.append((ids[cls[a]], ids[cls[b]], ok))
        k += 1
    return out


def product(e, d):
    """DFA for {y : e accepts y and d accepts F(F(y))}, reading y low bit first."""
    start = (0, 0, 0, 0)
    ids, states, rows = {start: 0}, [start], []
    k = 0
    while k < len(states):
        i, s1, s2, j = states[k]
        succ = []
        for b in (0, 1):
            t1, t2, out = ff_feed(s1, s2, (b,))
            t = (e[i][b], t1, t2, run(d, j, out))
            if t not in ids:
                ids[t] = len(states)
                states.append(t)
            succ.append(ids[t])
        ok = e[i][2] and d[run(d, j, ff_flush(s1, s2))][2]
        rows.append((succ[0], succ[1], ok))
        k += 1
    return rows


def padding_invariant(d):
    return all(d[a][2] == ok for a, _, ok in d)


def count(d, n):
    c = [int(ok) for _, _, ok in d]
    for _ in range(n):
        c = [c[a] + c[b] for a, b, _ in d]
    return c[0]


def finite_set_dfa(values):
    """Minimal padding-invariant DFA for a finite set, via residual sets."""
    start = frozenset(values)
    ids, states, rows = {start: 0}, [start], []
    k = 0
    while k < len(states):
        s = states[k]
        succ = []
        for b in (0, 1):
            t = frozenset(v // 2 for v in s if v % 2 == b)
            if t not in ids:
                ids[t] = len(states)
                states.append(t)
            succ.append(ids[t])
        rows.append((succ[0], succ[1], 0 in s))
        k += 1
    return rows


def equivalent(a, b):
    seen, todo = {(0, 0)}, deque([(0, 0)])
    while todo:
        p, q = todo.popleft()
        if a[p][2] != b[q][2]:
            return False
        for c in (0, 1):
            t = (a[p][c], b[q][c])
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return True


def main():
    bad = sum(f_apply(x) != F_scalar(x) for x in range(1 << 18))
    print("own transducer vs scalar recurrence, x < 2^18: %d mismatches" % bad)
    bad2 = 0
    for x in range(1 << 16):
        s1, s2, out = 0, 0, []
        y = x
        while y:
            y, b = divmod(y, 2)
            s1, s2, o = ff_feed(s1, s2, (b,))
            out.extend(o)
        out.extend(ff_flush(s1, s2))
        bad2 += sum(b << i for i, b in enumerate(out)) != F_scalar(F_scalar(x))
    print("own two-tick transducer vs F(F(x)), x < 2^16: %d mismatches" % bad2)
    e = parse_first(sys.argv[1])
    print("first reader: %d rows, padding invariant %s" % (len(e), padding_invariant(e)))
    d, sizes = e, [len(e)]
    print("comparisons  product  minimized  count below 2^32", flush=True)
    print("%11d %8s %10d %17d" % (1, "-", len(e), count(e, 32)), flush=True)
    for m in range(2, 12):
        raw = product(e, d)
        d = minimize(raw)
        sizes.append(len(d))
        print("%11d %8d %10d %17d  padding invariant %s" % (
            m, len(raw), len(d), count(d, 32), padding_invariant(d)), flush=True)
    print("final language equals the seven values:", equivalent(d, finite_set_dfa(SEVEN)))
    print("sizes", sizes)


if __name__ == "__main__":
    main()
