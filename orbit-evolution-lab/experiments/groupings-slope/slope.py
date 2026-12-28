"""Exact directed beam and a single deterministic maximizing-cycle path."""
from bisect import bisect_left
from collections import Counter, deque
import ctypes as ct
from fractions import Fraction
from hashlib import sha256
import sys
from time import process_time

from oel.grouping_reader import normalize
from oel.grouping_search import FLAT, encode, observation

BANDS = {"beam": (64,128,256,1024), "wide": (64,128,256,1024,65536),
         "cycle": (1 << 20,)}
MAX_ROWS = 1 << 24
QUARTER = Fraction(1,4)
FIELDS = ("parent", "i", "j", "status", "states", "sha256", "groups", "edges",
          "forward", "cuts", "rate", "K", "A", "cycle", "peak")


def buf(n):
    return (ct.c_int*n)()


def check(n):
    if n == -1:
        raise OverflowError("product cap")
    if n < 1:
        raise ValueError("native error")
    return n


def initial(code):
    r = normalize(observation(code), FLAT)
    return (ct.c_int*(3*r.states))(*(t for row,v in zip(r.step,r.label)
                                      for t in (*row,-1 if v is None else v))), r.moves


def table_id(table):
    if sys.byteorder != "little" or ct.sizeof(ct.c_int) != 4:
        raise RuntimeError("requires little-endian int32")
    return sha256(table).hexdigest()


class Node:
    def __init__(self, lib, code, table, moves, at):
        self.at, self.table, self.moves = at, table, (ct.c_int*len(moves))(*moves)
        self.n = len(table)//3
        groups = len(moves)
        if groups > 1024:
            raise OverflowError("scoring cap")
        size, cuts = ct.c_int(), ct.c_int()
        edges = buf(2*groups*groups)
        limit = min(MAX_ROWS, max(256, 6*self.n))
        while True:
            product = buf(3*limit)
            ne = lib.forward(code, self.n, table, limit, edges, ct.byref(size),
                             ct.byref(cuts), product)
            if ne != -1 or limit == MAX_ROWS:
                break
            limit = min(2*limit, MAX_ROWS)
        check(ne)
        self.product, self.size = product, size.value
        self.edges = tuple(zip(edges[:2*ne:2],edges[1:2*ne:2]))
        self.degree = Counter(i for i,j in self.edges)
        result, missing = buf(4+groups), ct.c_ulonglong()
        length = check(lib.score(groups,self.moves,ne,edges,result,ct.byref(missing)))
        a,b,c,count = result[:4]
        self.cycle = tuple(result[4:4+length])
        self.key = (Fraction(a,b),Fraction(c,b),count,self.n,cuts.value)
        self._tie = None

    def tie(self):
        if self._tie is None:
            self._tie = encode(dict(step=tuple(zip(self.table[::3],self.table[1::3])),
                                    label=[None if k<0 else k for k in self.table[2::3]],
                                    moves=list(self.moves)))
        return self._tie

    def __lt__(self, other):
        return self.key < other.key if self.key != other.key else self.tie() < other.tie()

    def splits(self, cycle_only):
        ring = tuple(zip(self.cycle,self.cycle[1:]+self.cycle[:1]))
        if cycle_only:
            for e in ring:
                if self.degree[e[0]] > 1:
                    yield e
                    return
        else:
            yield from ring
            yield from (e for e in self.edges if e not in ring)

    def split(self, lib, edge):
        if len(self.moves) >= 1024:
            raise OverflowError("scoring cap")
        result, moves = buf(3*self.size), buf(len(self.moves)+1)
        n = check(lib.split(self.size,self.product,*edge,len(self.moves),self.moves,result,moves))
        if n < self.n:
            raise ValueError("a refinement shrank the reader")
        table = buf(3*n)
        ct.memmove(table,result,ct.sizeof(table))
        return table, moves


def solve(lib, code, policy, attempts=100_000, cpu=600, *, control=False):
    start = process_time()
    bands = BANDS[policy]
    single = policy == "cycle"
    log, seen, rounds = [], {}, []
    first = best = hit = None

    def add(parent=None, edge=(-1,-1)):
        nonlocal first, best, hit
        at = len(log)+1
        row = [parent.at if parent else 0,*edge]
        if parent and parent.degree[edge[0]] == 1:
            log.append(row+["empty"])
            return
        table,moves = parent.split(lib,edge) if parent else initial(code)
        n = len(table)//3
        if n > bands[-1]:
            log.append(row+["memory",n])
            return
        token = table_id(table)
        if token in seen:
            log.append(row+["duplicate",n,seen[token]])
            return
        node = Node(lib,code,table,moves,at)
        seen[token] = at
        rate,offset,A,_,cuts = node.key
        if parent and rate > parent.key[0]:
            raise ValueError("a refinement raised the rate")
        peak = max(parent.size if parent else n,node.size)
        log.append(row+["ok",n,token,len(moves),len(node.edges),node.size,cuts,
                        str(rate),str(offset),A,list(node.cycle),peak])
        if best is None or node < best:
            best = node
        if rate < QUARTER:
            first = first or at
            if hit is None or n < hit.n:
                hit = node
        return node

    last = add()
    frontier = [last]
    stop = None
    while not stop:
        if not control and first:
            stop = "success"
            break
        if single and len(rounds) >= 512:
            stop = "depth"
            break
        active = deque((p,iter(p.splits(single))) for p in frontier)
        buckets = [[] for b in bands]
        begin = len(log)+1
        while active:
            if process_time()-start > cpu:
                stop = "cpu"
                break
            p, stream = active.popleft()
            try:
                e = next(stream)
            except StopIteration:
                continue
            if len(log) >= attempts:
                stop = "attempts"
                break
            active.append((p,stream))
            try:
                child = add(p,e)
            except OverflowError as problem:
                log.append([p.at,*e,"overflow"])
                stop = str(problem)
                break
            if child is not None:
                bucket = buckets[bisect_left(bands,child.n)]
                bucket.append(child)
                bucket.sort()
                del bucket[3:]
                if single:
                    last = child
        rounds.append(dict(start=begin,end=len(log),parents=[p.at for p in frontier]))
        frontier = [p for b in buckets for p in b]
        if not frontier and not stop:
            stop = ("memory" if single and log[-1][3]=="memory" else
                    "closed cycle" if single else "exhausted")
    terminal = hit if hit is not None else last if single else best
    return dict(code=code,policy=policy,bands=bands,attempts=len(log),stop=stop,
                first=first,best=terminal.at,fields=FIELDS,log=log,rounds=rounds,
                cpu=process_time()-start)
