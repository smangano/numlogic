# Shared helpers. 13815 labelling of the scanner: 13815 starts in A, 40374 starts in C.
T = {('A',0):('B',1), ('A',1):('C',0), ('B',0):('C',1), ('B',1):('B',1), ('C',0):('C',0), ('C',1):('A',1)}
def raw(s, u):
    """Raw scan: full output word of the scanner started in state s on u (zero padded), nothing dropped."""
    q = s; i = 0; y = 0
    while (u >> i) or q != 'C':
        b = (u >> i) & 1
        q, o = T[q, b]
        y |= o << i
        i += 1
    return y
def F(start, u):
    return raw(start, u) >> 1
def exit_state(start, u, k):
    q = start
    for i in range(k):
        q = T[q, (u >> i) & 1][0]
    return q
def lf(x): return bin(x)[2:][::-1].replace('0','.') if x else ''
def closure(K, gens='ABC'):
    """Depth-indexed closure of {0} under raw scans. Returns list of sets new[k]."""
    U = {0}; levels = [{0}]; frontier = {0}
    for k in range(1, K+1):
        new = set()
        for u in frontier:
            for s in gens:
                v = raw(s, u)
                if v not in U: new.add(v)
        U |= new; levels.append(new); frontier = new
    return levels
