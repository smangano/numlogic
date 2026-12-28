"""Costed search for small groupings. No corpus, training data or file inputs."""

from dataclasses import dataclass
from hashlib import sha256
import json
from random import Random
from time import perf_counter, process_time

from .grouping_edits import EDITS, distinction, edit, fresh, uniform
from .grouping_graph import score, verify
from .grouping_policy import beam
from .grouping_product import Product, _terminal, certify, product, scanner
from .grouping_reader import Moore, bounded_normalize
from .scanner import tick

BANDS = (16, 32, 64)
LIMIT = 16_384
CUTS = 4_096
ATTEMPTS = 512
SECONDS = 120
DIRECT = ("uniform", "directed")
PAIRED = ("random", "neutral", "evolution")
RUNS = tuple((arm, 0) for arm in DIRECT) + tuple(
    (arm, seed) for seed in range(8) for arm in PAIRED)
FLAT = Moore(0, ((0, 0),), (0,))


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(obj):
    return sha256(encode(obj)).hexdigest()


def observation(code):
    """Construct the supplied move from the dropped wire and the terminal flush."""
    rows = scanner(code)
    # Empty input and the first bit are special. For longer words the last
    # transition consumes a high 1. High zeros can still be extended.
    queue = [(None, tick(rows, 0).bit_length())]
    edges, labels = [], []
    for q, delta in queue:
        labels.append(delta)
        dest = []
        for bit in (0, 1):
            state = rows[2*(q or 0) + bit][0]
            move = 0
            if bit:
                move = (tick(rows, 1).bit_length() - 1 if q is None else
                        _terminal(rows, q).bit_length() - 2)
            key = state, move
            if key not in queue:
                queue.append(key)
            dest.append(queue.index(key))
        edges.append(tuple(dest))
    return Moore(0, tuple(edges), tuple(labels))


def signature(moves, edges):
    """Count admitted G/S words. A heap index encodes length and word together."""
    masks = [[0]*len(moves) for _ in range(2)]
    for i, j in edges:
        if moves[i] in (1, -2):
            masks[moves[i] == -2][i] |= 1 << j
    level = [(1, (1 << len(moves))-1)]
    count, short = 0, 0
    for depth in range(1, 9):
        new = []
        for prefix, states in level:
            for bit, mask in enumerate(masks):
                s, targets = states, 0
                while s:
                    v = s & -s
                    targets |= mask[v.bit_length()-1]
                    s ^= v
                if targets:
                    word = 2*prefix + bit
                    new.append((word, targets))
                    if depth <= 5:
                        short |= 1 << word
        count += len(new)
        level = new
    # Complement within all length 1..5 words, positions 2..63.
    return count, ((1 << 64)-4) ^ short


def rank(record):
    from fractions import Fraction
    return (Fraction(record["rate"]), Fraction(record["K"]), record["A"],
            len(record["reader"]["step"]), len(record["cuts"]), encode(record["reader"]))


def band(n):
    return next(cap for cap in BANDS if n <= cap)


@dataclass
class Candidate:
    graph: Product
    record: dict
    key: tuple

    @property
    def id(self):
        return self.record["id"]

    @property
    def size(self):
        return self.graph.joint.states

    def splits(self):
        cycle = self.record["cycle"]
        first = tuple(zip(cycle, cycle[1:] + cycle[:1]))
        yield from first
        yield from (edge for edge in self.graph.edges if edge not in first)


def stream(seed, label):
    key = f"oel-groupings-v1/{seed}/{label}".encode("ascii")
    return Random(int.from_bytes(sha256(key).digest(), "big"))


class Search:
    def __init__(self, code, seed):
        self.code, self.obs = code, observation(code)
        self.archive, self.cells, self.log = {}, {}, []
        self.draw, self.select, self.mutate = (stream(seed, label)
                                              for label in ("fresh", "parent", "edit"))

    def propose(self, kind, parents=(), edge=None):
        log = dict(attempt=len(self.log)+1, kind=kind, parents=[p.id for p in parents])
        self.log.append(log)
        try:
            if kind == "base":
                raw = FLAT
            elif kind == "fresh":
                raw = fresh(self.draw)
                log["draw"] = digest(vars(raw))
            elif kind == "uniform":
                raw = uniform(parents[0].graph)
            elif kind == "directed":
                log["operands"] = edge
                if sum(i == edge[0] for i, _ in parents[0].graph.edges) < 2:
                    log["status"] = "empty"
                    return None
                raw = parents[0].graph.split(edge)
            else:
                raw, log["operands"] = edit(kind, self.mutate, *(p.graph for p in parents))
                if raw is None:
                    log["status"] = "impossible"
                    return None
            joint, peak = bounded_normalize(self.obs, raw, limit=LIMIT)
            reader = dict(step=joint.step, label=joint.label, moves=joint.moves)
            token = digest(reader)
            log.update(id=token, states=joint.states, peak=peak)
            if joint.states > BANDS[-1]:
                log["status"] = "memory"
                return None
            # Record separations even when an edit rediscovers an archived child.
            log["distinctions"] = []
            for parent in parents:
                pair, cost = distinction(parent.graph.joint, joint, with_peak=True)
                log["peak"] = max(log["peak"], cost)
                if (parent.id == token) != (pair is None):
                    raise ValueError("partition mismatch")
                log["distinctions"].append(pair)
            if token in self.archive:
                if self.archive[token].graph.joint != joint:
                    raise ValueError("identity collision")
                log["status"] = "duplicate"
                return None
            graph = product(self.code, joint, limit=LIMIT)
            log["peak"] = max(log["peak"], len(graph.step))
            _, cuts = certify(self.code, joint, graph.witnesses, limit=CUTS)
        except OverflowError as exc:
            if str(exc) == "cut limit":
                log["status"] = "cuts"
            else:
                log.update(status="intermediate", peak=LIMIT, stage=str(exc))
            return None
        proof = score(joint.moves, graph.edges)
        verify(joint.moves, graph.edges, proof)
        count, missing = signature(joint.moves, graph.edges)
        data = dict(id=token, reader=reader, witnesses=graph.witnesses,
                    forward=len(graph.step), cuts=cuts, potential=proof.potential,
                    cycle=proof.cycle, rate=str(proof.rate), K=str(proof.allowance),
                    A=count, missing=missing)
        return Candidate(graph, data, rank(data))

    def admit(self, child):
        if child is not None:
            self.log[-1]["status"] = "admitted"
            self.archive[child.id] = child
            cell = (child.record["missing"], band(child.size))
            if cell not in self.cells or child.key < self.cells[cell].key:
                self.cells[cell] = child

    def stochastic(self, arm):
        # Attempts 2..16 are fresh, followed by 24, 32, ... in both inherited arms.
        if arm == "random" or len(self.log) < 16 or (len(self.log)+1) % 8 == 0:
            return self.propose("fresh")
        pool = tuple((self.cells if arm == "evolution" else self.archive).values())
        kind = self.mutate.choice(EDITS)
        parents = tuple(self.select.choice(pool) for _ in range(2 if kind == "join" else 1))
        return self.propose(kind, parents)


def run(code, arm, seed, attempts=ATTEMPTS, seconds=SECONDS):
    start, wall = process_time(), perf_counter()
    if (arm, seed) not in RUNS or not 1 <= attempts <= ATTEMPTS or not 0 < seconds <= SECONDS:
        raise ValueError("invalid arm or budget")
    s = Search(code, seed)
    initial = s.propose("base")
    if initial is None or process_time()-start >= seconds:
        raise TimeoutError("initial observation unavailable")
    s.admit(initial)
    stop = "attempts"
    if arm == "directed":
        def evaluate(parent, edge):
            child = s.propose("directed", (parent,), edge)
            if process_time()-start >= seconds:
                s.log[-1]["status"] = "late"
                return None
            s.admit(child)
            return child

        result = beam(initial, Candidate.splits, evaluate, key=lambda x: x.key,
                      states=lambda x: x.size, identity=lambda x: x.id,
                      max_attempts=attempts, clock=lambda: process_time()-start,
                      cpu_seconds=seconds-(process_time()-start))
        stop = result.stop
        if stop == "cpu":
            retained = {p.id for p in result.archive}
            for entry in s.log:
                if entry["status"] == "admitted" and entry["id"] not in retained:
                    s.archive.pop(entry["id"])
                    entry["status"] = "late"
        elif tuple(s.archive) != tuple(p.id for p in result.archive):
            raise ValueError("beam archive disagreement")
    else:
        last = initial
        while len(s.log) < attempts:
            if process_time()-start >= seconds:
                stop = "cpu"
                break
            child = (s.propose("uniform", (last,)) if arm == "uniform"
                     else s.stochastic(arm))
            if process_time()-start >= seconds:
                s.log[-1]["status"] = "late"
                stop = "cpu"
                break
            s.admit(child)
            if arm == "uniform":
                if child is None:
                    stop = "uniform-" + s.log[-1]["status"]
                    break
                last = child
    winners = {str(cap): min((c for c in s.archive.values() if c.size <= cap),
                             key=lambda c: c.key).id for cap in BANDS}
    cpu = process_time()-start
    if cpu >= seconds:
        stop = "cpu"
    return dict(code=code, arm=arm, seed=seed, budget=attempts, stop=stop,
                cpu=cpu, elapsed=perf_counter()-wall, fixed=initial.size, winners=winners,
                attempts=s.log, archive=[x.record for x in s.archive.values()])
