"""Single isolated M15 run. Generator -> proposal -> independent verdict."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
from random import Random
import resource
import time

from . import m15check as check, m15proof as referee
from .m15program import (METHODS, choose, distance, measure, pattern, potential,
                         schedule)


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + children.ru_utime + children.ru_stime


def digest(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def cost(i, u):
    total, q = 0, i % 2
    while u:
        if u % 2:
            q = 1-q
        else:
            total += q
            q = 1
        u >>= 1
    return total


class System:
    """Raw G, Boolean unrolling B, and paired O stream. No reference labels."""
    def __init__(self, seed):
        rng = Random(29013 + seed)
        names = list(range(3))
        rng.shuffle(names)
        self.rows = {(names[q], bit): (names[v], out) for q, row in enumerate(
            (((1, 0), (2, 0)), ((2, 1), (1, 1)), ((2, 0), (0, 1))))
            for bit, (v, out) in enumerate(row)}
        self.start = tuple(names[q] for q in (0, 1, 0, 1, 1, 1))
        self.rules = [(2, (23, 9, 21, 26, 29, 11)), (3, (15, 21, 27, 29, 11, 23))]
        rng.shuffle(self.rules)
        self.probes = [(i, u) for i in range(6) for u in range(32)]
        self.probes += [(rng.randrange(6), rng.getrandbits(rng.randrange(6, 25)))
                        for _ in range(192)]
        rng.shuffle(self.probes)
        self.probes += [(i, u) for i in range(6) for u in range(32, 1024)]
        self.ticks = [self.observe(i, u) for i, u in self.probes]

    def wires(self, i, u):
        q = self.start[i]
        for j in range(u.bit_length()+2):
            q, out = self.rows[q, (u >> j) & 1]
            yield out

    def observe(self, i, u):
        v = sum(b << j for j, b in enumerate(self.wires(i, u))) >> 1
        j = (i+1) % 6
        return i, u, v, cost(j, v)-cost(i, u)


def block_name(rule):
    """Private mapping for the independent checker only."""
    for label, expected in check._BLOCKS.items():
        if rule == expected:
            return label
    raise ValueError("unknown rule")


def word(bitlist, n):
    return sum(bitlist[j % len(bitlist)] << j for j in range(n))


def edge_sets(samples, context, period):
    """Split observed signed edges by a nearby bit or use one joint graph."""
    sign, offset = context
    edges = set()
    for i, u, h, g, b, f in samples:
        delta = b-h
        split = sign == "both" or (sign == "up" and delta > 0) or (
            sign == "down" and delta < 0)
        if split:
            group = ((u >> (h+offset)) & 1 if h+offset >= 0 else 0,)
        else:
            group = (0, 1)
        for d in group:
            edges.add(((d, i, h % period, g), (d, (i+1) % 6, b % period, f), delta))
    return sorted(edges)


class Trial:
    def __init__(self, method, seed, mask=None):
        self.method, self.seed, self.mask = method, seed, mask
        self.system = System(seed)
        self.records, self.counts, self.pruned = [], Counter(), set()
        self.history = {"costs": {}}
        self.trace = hashlib.sha256()
        self.at = self.best = self.tables = 0
        self.evidence = None
        self.growth = {}
        self.seen = set()
        self.pcalls = Counter()
        self.signal = lru_cache(maxsize=2048)(self._signal)
        self.checks = set()
        # Caches are local to one presentation and one method.
        self.readings = lru_cache(maxsize=64)(self._readings)
        self.projected = lru_cache(maxsize=64)(self._projected)
        self.summaries = lru_cache(maxsize=128)(self._summaries)
        self.new("tick", "compare counter before and after scan",
                 "Counter never rises on a tick", check.check_tick())
        for num, rule in enumerate(self.system.rules):
            result = check.check_removal(block_name(rule))
            delta = result["delta"]
            ident = self.new("removal", f"classify rule {num}",
                             f"Removal {num} changes counter by {delta}", result)
            self.history["costs"][num] = delta, ident

    def record(self, kind, program, claim, verdict, evidence, parents=()):
        ident = len(self.records)+1
        self.records.append(dict(id=ident, at=self.at, kind=kind, program=str(program),
                                 claim=claim, verdict=verdict, evidence=str(evidence),
                                 parents=sorted(set(parents))))
        return ident

    def new(self, kind, program, claim, result, parents=()):
        if not result["ok"]:
            raise ValueError("unchecked premise")
        return self.record(kind, program, claim, "checked",
                           f"{result['states']} cases or states. {result['reason']}", parents)

    def _readings(self, reader, domain):
        return [(i, u, v, measure(reader, i, u), measure(reader, (i+1) % 6, v))
                for i, u, v, delta in self.system.ticks if not delta or domain == "all"]

    def prefix(self, reader):
        """Study residual problems, retaining all checked products as helpers."""
        if reader in self.growth:
            return self.growth[reader]
        records = []
        for k, (delta, parent) in self.history["costs"].items():
            if delta < 0:
                continue
            rule = self.system.rules[k]
            if reader[0] == "first":
                g = check.check_gain(reader[1:], block_name(rule))
                if not g["ok"]:
                    return False, (), False, g["witness"]
                records.append(self.new("gain", reader, f"Restoring rule {k} raises the measurement",
                                        g, [parent]))
                self.history.setdefault("gain", (reader, records[-1]))
            else:
                g = check.fold_gain(reader, block_name(rule))
                if g:
                    records.append(self.new("gain", reader, f"Restoring rule {k} raises the measurement",
                                            g, [parent]))
                    self.history.setdefault("gain", (reader, records[-1]))
                    continue
                shift, digits = rule
                for i, u in self.system.probes[:384]:
                    j = (i-shift) % 6
                    if measure(reader, j, digits[j]+32*u) <= measure(reader, i, u):
                        return False, (), False, [i, u]
        if reader[0] == "first":
            # Ask for a constant absolute increment only when observed.
            diffs = {abs(y-x) for _, _, _, x, y in self._readings(reader, "flat")[:48]}
            if diffs == {1}:
                m = check.check_motion(reader[1:])
                if m["ok"]:
                    records.append(self.new("motion", reader,
                        "Absolute change is one on every equal-cost tick", m, [1]))
                    self.history.setdefault("motion", (reader, records[-1]))
        return True, tuple(records), len(records) > 1, None

    def _projected(self, reader, refs, metric, domain):
        # Generate probes near the candidate word, without privileged cases.
        rows = list(self.readings(reader, domain))
        for i, ref in enumerate(refs):
            for j in range(1, 25):
                prefix = ref & ((1 << j)-1)
                for x in (prefix, prefix ^ (1 << (j-1))):
                    for tail in (0, 1, 2, 3):
                        u = x | (tail << j)
                        _, _, v, change = self.system.observe(i, u)
                        if not change or domain == "all":
                            rows.append((i, u, v, measure(reader, i, u),
                                         measure(reader, (i+1) % 6, v)))
        return [(i, u, h, distance(metric, u, refs[i], h),
                 b, distance(metric, v, refs[(i+1) % 6], b)) for i, u, v, h, b in rows]

    def _summaries(self, reader, refs, metric, domain, cap):
        rows = []
        for row in self.projected(reader, refs, metric, domain):
            i, u, h, g, b, f = row
            if f > max(g, cap) or (g > cap and b < h and f >= g):
                return (), (i, u, h, g, b, f)
            if g <= cap:
                rows.append(row)
        # Remove repeated observations before building differently split graphs.
        return tuple(dict.fromkeys((i, ((u << 2) >> h) & 31, h, g, b, f)
                                   for i, u, h, g, b, f in rows)), None

    def _signal(self, rule, stride, transforms):
        signals = tuple(pattern(i, self.system.rules[rule], stride, transforms)
                        for i in range(6))
        return tuple(word(signal, 48) for signal in signals), len(signals[0])

    def attempt(self, plan):
        reader, rules, parents = choose(self.history, plan)
        if plan.reader[0] == "use" and reader:
            self.pcalls[plan.reader[1]] += 1
        if not reader:
            self.pruned.add((plan.reader, plan.source))
            return 0, "absent helper", ()
        if self.mask is not None and reader == self.mask:
            return 0, "withheld", ()
        before = len(self.history)
        valid, certs, uniform, witness = self.prefix(reader)
        if len(self.history) > before:
            self.pruned.difference_update([key for key in self.pruned
                                           if key[0][0] == "use" and key[0][1] in self.history])
        self.growth[reader] = valid, certs, uniform, witness
        if not valid:
            self.pruned.add((plan.reader, plan.source))
            return 0, "gain failed", witness
        parents = tuple(parents) + certs + tuple(self.history["costs"][k][1] for k in rules)
        level = 1 + len(certs)
        data = ()
        for rule in rules:
            refs, inferred = self.signal(rule, plan.stride, plan.transforms)
            period = plan.period or inferred
            key = reader, refs, plan.metric, plan.domain, plan.cap, period, plan.context
            if key in self.seen:
                continue
            self.seen.add(key)
            # Reject conjectures cheaply on a common paired O prefix.
            for i, u, v, h, b in self.readings(reader, plan.domain)[:96]:
                g = distance(plan.metric, u, refs[i], h)
                f = distance(plan.metric, v, refs[(i+1) % 6], b)
                if f > max(g, plan.cap) or (g > plan.cap and b < h and f >= g):
                    data = i, u, h, g, b, f
                    break
            else:
                cases, miss = self.summaries(reader, refs, plan.metric, plan.domain, plan.cap)
                if miss:
                    data = miss
                    continue
                if not cases:
                    continue
                level = max(level, 4)
                # _summaries keeps only the five bits used by any context.
                rows = ((i, (local << h) >> 2, h, g, b, f)
                        for i, local, h, g, b, f in cases)
                edges = edge_sets(rows, plan.context, period)
                prices = potential(edges)
                if prices is None:
                    data = (len(edges), "sample positive cycle")
                    continue
                level = 5
                self.tables += 1
                exported = referee.project(prices, period)
                # No rejected row or score from the verifier leaks to selection.
                if referee.accepts(exported):
                    proof = referee.kernel(exported)
                    sample = self.record("finite graph", plan, "Signed prices cover observed edges",
                                         "sample", f"{len(edges)} edges. Period {period}.", parents)
                    self.record("kernel", "verify submitted prices", "No infinite chain of removals",
                                "proved", proof, [sample])
                    self.evidence = dict(reader=reader, plan=plan.parts(), rule=rule,
                                         period=period, prices=exported, proof=proof,
                                         edges=edges, at=self.at)
                    return 6, "closed", (len(edges), period)
                data = len(edges), period
        return level, ("price" if level == 5 else "closed region" if level == 4
                       else "region failed" if data else "duplicate"), data

    def run(self, limit, cpu_stop, log=None):
        gen = schedule(self.method, self.seed, self.pruned)
        score = None
        status = "proposal cap"
        while self.at < limit:
            if cpu() >= cpu_stop:
                status = "CPU reserve"
                break
            try:
                proposal = gen.send(score)
            except StopIteration:
                status = "enumerated"
                break
            plan, ancestry = proposal
            self.at += 1
            score, outcome, data = self.attempt(plan)
            self.counts[outcome] += 1
            entry = repr((plan.parts(), ancestry, score, outcome, data)).encode()+b"\n"
            self.trace.update(entry)
            if log is not None:
                log.write(entry)
            if outcome not in self.checks or score > self.best:
                self.checks.add(outcome)
                if outcome != "closed":
                    self.record("search", plan, outcome,
                                "rejected" if outcome.endswith("failed") else "sample",
                                f"Level {score}. Evidence {data}. Ancestors {ancestry}.")
            self.best = max(self.best, score)
            if self.evidence:
                status = "proved"
                break
        return dict(method=self.method, seed=self.seed, attempts=self.at, status=status,
                    success=self.evidence is not None, checked=sum(
                        r["verdict"] == "checked" for r in self.records),
                    records=self.records, counts=dict(self.counts), best=self.best,
                    tables=self.tables, calls=dict(self.pcalls), distinct=len(self.seen), trace=self.trace.hexdigest(),
                    probes=digest(self.system.ticks), certificate=self.evidence)
