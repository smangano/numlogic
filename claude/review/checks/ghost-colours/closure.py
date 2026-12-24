# Exact closure test for the window language Inv_m of coloured tapes (hand rule: '1', '.', ':' = zero that once held a one).
# Inv_m = tapes x such that every length-m window of '^' + x + '$' occurs in the reachable sample (file fac_<start>.pkl).
# Question: does x in Inv_m imply F(x) in Inv_m ?  Exhaustive search of the product automaton; prints a counterexample if not.
import sys, json, collections
from ucore import T
start = sys.argv[1]; m = int(sys.argv[2])
FAC = {int(k): set(v) for k, v in json.load(open(f'fac_{start}.json')).items()}
def okw(w):
    w = w[-m:]
    return w in FAC[len(w)]
def wr(q, ch):
    b = 1 if ch == '1' else 0
    q2, o = T[q, b]
    if o == 1: s = '1'
    elif q == 'A': s = ':'
    else: s = ':' if ch == ':' else '.'
    return q2, s
def finish(inw, q, outw, lastout):
    """input so far ends with its top '1' (already appended to inw); lastout = output symbol of that top cell (None if dropped)"""
    if not okw(inw + '$'): return None          # not a legal input
    o = outw
    if lastout is not None and lastout == '1':
        o2 = o + '1'
        if not okw(o2): return 'bad'
        o = o2
    # tail
    qq = q
    while qq != 'C':
        qq, s = wr(qq, '.')
        o2 = o + s
        if not okw(o2): return 'bad'
        o = o2
    if o == '^': return 'ok' if '^$' in FAC[2] else 'bad'
    return 'ok' if okw(o + '$') else 'bad'
init = ('^', start, '^', 0)        # (input window, scanner state, output window, cells read so far capped at 1)
par = {init: None}; queue = collections.deque([init]); bad = None; nstates = 0
while queue and bad is None:
    u = queue.popleft(); nstates += 1
    inw, q, outw, k = u
    for ch in '1.:':
        w = inw + ch
        if not okw(w): continue
        q2, s = wr(q, ch)
        # option 1: this cell is the top (must be a one)
        if ch == '1':
            r = finish(w, q2, outw, None if k == 0 else s)
            if r == 'bad': bad = (u, ch, 'top'); break
        # option 2: more cells follow; the output of this cell is final unless it is cell 0
        if k == 0: o2 = outw
        else:
            o2 = outw + s
            if not okw(o2):
                # real violation only if the input can still be completed legally; test by direct search below
                bad = (u, ch, 'interior'); break
        v = (w[-(m-1):], q2, o2[-(m-1):], 1)
        if v not in par: par[v] = (u, ch); queue.append(v)
from gcore import step as _step
e = _step(start, '')                       # the empty tape is not reached by the search above
if '^$' in FAC[2] and ('^' + e + '$')[-m:] not in FAC[min(m, len(e) + 2)]: bad = (init, '', 'empty tape')
if bad is None:
    print(f"start {start} m={m}: CLOSED. {nstates} product states explored, no legal tape leaves the window language.")
else:
    u, ch, kind = bad; word = [ch]
    while par[u] is not None: u, c = par[u]; word.append(c)
    print(f"start {start} m={m}: NOT closed ({kind}); prefix of a tape whose image leaves the language: {''.join(reversed(word))}")
