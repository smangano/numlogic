"""Paired archive search. All evolving state is private to a single arm and seed."""

from base64 import b64decode, b64encode
from collections import Counter
from ctypes import CDLL, c_int, c_ulonglong, byref
from fractions import Fraction
from hashlib import sha256
from time import process_time, monotonic

from oel.grouping_edits import fresh, edit, EDITS
from oel.grouping_policy import beam
from oel.grouping_reader import Joint
from oel.grouping_search import FLAT, observation, stream, encode

ATTEMPTS = 20_000
CAPS = (64, 128, 256)
BANDS = CAPS + (1024,)
LIMIT = 16_384
CUTS = 4096
ARMS = ("random", "neutral", "evolution", "structure")
RUNS = (("directed", 0), ("uniform", 0)) + tuple(
    (arm, seed) for seed in range(8) for arm in ARMS)
# Use integer array indices within a run. Sequence numbers survive compression.
FIELDS = ("kind", "parents", "operands", "status", "peak", "states", "data")


def unpack(data):
    """Portable reader for the compressed ledger. Root 0, high zero label -1."""
    from struct import iter_unpack
    rows = list(iter_unpack("<HHh", b64decode(data["table"], validate=True)))
    return Joint(tuple((a,b) for a,b,_ in rows),
                 tuple(i if i >= 0 else None for _,_,i in rows), tuple(data["moves"]))


def identity(joint):
    return encode(dict(step=joint.step, label=joint.label, moves=joint.moves))


def shape(joint):
    """One visit per integer in [0,256). Prefixes may have invalid final bits."""
    states = [0]
    labels = [joint.label[0]]
    for _ in range(8):
        labels.extend(joint.label[joint.step[s][1]] for s in states)
        states = [dest for s in states for dest in joint.step[s]]
    sizes = Counter(labels)
    groups = Counter(joint.moves[i] for i in sizes)
    return (groups[1], groups[-2], groups[0], max(sizes.values()))


def flat(reader):
    n = len(reader.step)
    return n, (c_int*(3*n))(*(a for pair,v in zip(reader.step, reader.label) for a in (*pair,v)))


class Pick:
    """Carry only the reader and priority. Rebuild products on demand."""
    def __init__(self, at, joint, table, key, cycle, successors):
        self.at, self.joint, self.table = at, joint, table
        self.key, self.cycle, self.edges = key, cycle, successors

    @property
    def n(self):
        return self.joint.states

    def splits(self):
        order = tuple(zip(self.cycle, self.cycle[1:]+self.cycle[:1]))
        yield from order
        yield from (e for e in self.edges if e not in order)


def bounded(n):
    if n == -1:
        raise OverflowError
    if n <= 0:
        raise ValueError("native error")
    return n


class Engine:
    def __init__(self, lib, code):
        self.lib, self.code = lib, code
        self.no, self.obs = flat(observation(code))
        self.raw, self.out = ((c_int * (3*LIMIT))() for _ in range(2))
        self.edges = (c_int * (2*LIMIT))()
        self.moves, self.result = ((c_int * LIMIT)() for _ in range(2))
        self.peak, self.forward, self.cuts = c_int(), c_int(), c_int()
        self.missing = c_ulonglong()

    def build(self, n, table, edge=(-2,0)):
        return bounded(self.lib.product(self.code, n, table, LIMIT, self.edges,
                                        byref(self.forward), byref(self.cuts),
                                        *edge, self.raw))

    def proposal(self, kind, parents, edge, draw, mutate, record):
        if kind == "base":
            return flat(FLAT)
        if kind == "fresh":
            raw = fresh(draw)
            record[2] = sha256(encode(vars(raw))).hexdigest()[:24]
            return flat(raw)
        p = parents[0]
        if kind == "join":
            other = parents[1]
            size = self.lib.joinraw(p.n, p.table, other.n, other.table,
                                    len(other.joint.moves), LIMIT, self.raw)
            return bounded(size), self.raw
        if kind in ("preimage", "uniform", "directed"):
            degree = Counter(i for i,j in p.edges)
            if kind == "preimage":
                choices = [e for e in p.edges if degree[e[0]] > 1]
                if not choices:
                    return None
                edge = mutate.choice(choices)
            if kind == "uniform":
                edge = (-1,0)
            record[2] = edge
            if kind == "directed" and degree[edge[0]] < 2:
                record[3] = "empty"
                return None
            self.build(p.n, p.table, edge)
            return self.forward.value, self.raw
        raw, record[2] = edit(kind, mutate, p)
        return None if raw is None else flat(raw)

    def normalized(self, raw):
        n = bounded(self.lib.norm(self.no, self.obs, *raw, LIMIT, self.out,
                                  self.moves, byref(self.peak)))
        return n, self.peak.value

    def evaluate(self, n, at):
        # Each output row is written by norm. Do not reuse workspace in parents.
        buf = self.out[:3*n]
        labels = buf[2::3]
        vertices = max(labels)+1
        joint = Joint(tuple(zip(buf[::3], buf[1::3])),
                      tuple(None if i == -1 else i for i in labels),
                      tuple(self.moves[:vertices]))
        ne = self.build(n, self.out)
        cuts, forward = self.cuts.value, self.forward.value
        if cuts > CUTS:
            return None, None
        k = bounded(self.lib.score(vertices, self.moves, ne, self.edges,
                                   self.result, byref(self.missing)))
        a,b,c,count = self.result[:4]
        key = (Fraction(a,b), Fraction(c,b), count, n, cuts, identity(joint))
        cycle = tuple(self.result[4:4+k])
        edges = tuple(zip(self.edges[:2*ne:2], self.edges[1:2*ne:2]))
        pick = Pick(at, joint, (c_int*(3*n))(*buf), key, cycle, edges)
        from struct import pack
        data = dict(table=b64encode(pack("<"+"h"*len(buf), *buf)).decode(),
                    moves=joint.moves, forward=forward, cuts=cuts, rate=str(key[0]),
                    K=str(key[1]), A=count, missing=self.missing.value,
                    edges=ne, cycle=cycle)
        return pick, data


def run(lib, code, arm, seed, attempts=ATTEMPTS):
    start, wall = process_time(), monotonic()
    if (arm, seed) not in RUNS or not 1 <= attempts <= ATTEMPTS:
        raise ValueError("arm, seed or cost")
    engine = Engine(lib, code)
    draw, choose, mutate = (stream(seed, label) for label in ("fresh","parent","edit"))
    records, archive, elites, cells, seen = [], [], [], {}, {}
    best = {}
    def offer(kind, parents=(), edge=None):
        at = len(records)+1
        log = [kind, [p.at for p in parents], (), "impossible", 0, 0, None]
        records.append(log)
        try:
            raw = engine.proposal(kind, parents, edge, draw, mutate, log)
            if raw is None:
                return None
            n, peak = engine.normalized(raw)
            log[4:6] = peak, n
            if n > BANDS[-1]:
                log[3] = "memory"
                return None
            # Canonical joint label IDs alone don't encode the supplied move.
            # The observation and root are fixed for the whole run.
            token = sha256(memoryview(engine.out).cast("B")[:12*n]).digest()
            if token in seen:
                log[3], log[6] = "duplicate", seen[token]
                return None
            candidate, data = engine.evaluate(n, at)
            log[4] = max(peak, engine.forward.value)
            if candidate is None:
                log[3], log[6] = "cuts", engine.cuts.value
                return None
        except OverflowError:
            log[3], log[4] = "intermediate", LIMIT
            return None
        seen[token] = at
        log[3], log[6] = "admitted", data
        if arm == "neutral":
            archive.append(candidate)
        if arm in ("evolution", "structure"):
            descriptor = shape(candidate.joint) if arm == "structure" else data["missing"]
            cell = (descriptor, next(b for b in BANDS if n <= b))
            slot = cells.setdefault(cell, len(elites))
            if slot == len(elites):
                elites.append(candidate)
            elif candidate.key < elites[slot].key:
                elites[slot] = candidate
        for cap in CAPS:
            if n <= cap and (cap not in best or candidate.key < best[cap].key):
                best[cap] = candidate
        return candidate

    base = offer("base")
    if base is None:
        raise ValueError("missing initial partition")
    stop = "attempts"
    if arm == "directed":
        result = beam(base, Pick.splits, lambda p,e: offer(arm,(p,),e),
                      key=lambda c:c.key, states=lambda c:c.n, identity=lambda c:c.at,
                      bands=BANDS, max_attempts=attempts, cpu_seconds=86400)
        if result.stop == "cpu" or len(result.archive) != len(seen):
            raise RuntimeError("incomplete directed search")
        stop = result.stop
    elif arm == "uniform":
        last = base
        while len(records) < attempts:
            last = offer(arm, (last,))
            if last is None:
                stop = "uniform-" + records[-1][3]
                break
    else:
        while len(records) < attempts:
            if arm == "random" or len(records)<16 or (len(records)+1)%8 == 0:
                offer("fresh")
            else:
                kind = mutate.choice(EDITS)
                pool = archive if arm == "neutral" else elites
                parents = tuple(choose.choice(pool) for _ in range(2 if kind=="join" else 1))
                offer(kind, parents)
    winners = {str(cap): dict(at=p.at, sha256=sha256(p.key[-1]).hexdigest())
               for cap,p in best.items()}
    return dict(code=code, arm=arm, seed=seed, budget=attempts, fixed=base.n,
                winners=winners, stop=stop, fields=FIELDS, log=records,
                cpu=process_time()-start, elapsed=monotonic()-wall)
