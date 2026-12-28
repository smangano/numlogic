"""Deterministic comparison policy and eligibility for independent review."""

from bisect import bisect_left
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from time import process_time


@dataclass(frozen=True)
class BeamResult:
    archive: tuple
    frontier: tuple
    attempts: int
    stop: str


def beam(start, proposals, evaluate, *, key, states, identity,
         bands=(16, 32, 64), width=3, max_attempts=512, cpu_seconds=120,
         clock=process_time) -> BeamResult:
    """Advance one round of strict refinements at a time.

    proposals(parent) yields descriptors in priority order (cycle edges
    first). evaluate(parent, descriptor) returns a candidate or None. The
    caller supplies normalized partition identities and a deterministic
    ascending rank key including a final tie-break. The start costs one
    attempt. Each distinct admitted candidate stays in the archive even
    if pruned from the next frontier.

    CPU accounting is cooperative. A callback that reaches the deadline
    invalidates the run ('cpu'), and its late result cannot be admitted.
    """
    if (type(width) is not int or width < 1 or type(max_attempts) is not int
            or max_attempts < 1 or not isfinite(cpu_seconds) or cpu_seconds <= 0):
        raise ValueError("invalid beam width or work budget")
    bands = tuple(bands)
    if (not bands or any(type(b) is not int or b <= 0 for b in bands)
            or bands != tuple(sorted(set(bands)))):
        raise ValueError("expected increasing positive state limits")
    deadline = clock() + cpu_seconds
    archive, seen = [], set()
    frontier = ()
    attempts = 1

    def descriptors(parent):
        # Defer even the creation of a parent's proposals until its turn.
        yield from proposals(parent)

    def check_time():
        if clock() >= deadline:
            raise TimeoutError

    try:
        size = states(start)
        if type(size) is not int or not 1 <= size <= bands[-1]:
            raise ValueError("start outside memory budget")
        seen.add(identity(start))
        check_time()
        archive.append(start)
        frontier = (start,)
        while True:
            active = deque((parent, descriptors(parent)) for parent in frontier)
            buckets = [[] for _ in bands]
            while active and attempts < max_attempts:
                check_time()
                parent, stream = active.popleft()
                try:
                    edit = next(stream)
                except StopIteration:
                    continue
                active.append((parent, stream))
                attempts += 1
                check_time()
                candidate = evaluate(parent, edit)
                check_time()
                if candidate is None:
                    continue
                size = states(candidate)
                if type(size) is not int or not 1 <= size <= bands[-1]:
                    continue
                token = identity(candidate)
                if token in seen:
                    continue
                bucket = buckets[bisect_left(bands, size)]
                bucket.append((key(candidate), candidate))
                bucket.sort(key=lambda item: item[0])
                del bucket[width:]
                check_time()
                seen.add(token)
                archive.append(candidate)

            children = tuple(candidate for bucket in buckets for _, candidate in bucket)
            check_time()
            if attempts >= max_attempts:
                return BeamResult(tuple(archive), children or frontier, attempts, "attempts")
            if not children:
                return BeamResult(tuple(archive), frontier, attempts, "exhausted")
            frontier = children
    except TimeoutError:
        return BeamResult(tuple(archive), frontier, attempts, "cpu")


def eligible(rate, direct_rates, *, complete, witness_verified=False,
             archive_clear=False) -> bool:
    """Permit review only. No holdout data or transient scores enter here.

    complete attests that all required arms, proofs and comparisons finished
    successfully. direct_rates contains the uniform and directed results in
    the same memory band. A witness must pass both independent checks.
    """
    if (complete is not True or type(rate) is not Fraction
            or not isinstance(direct_rates, (tuple, list)) or len(direct_rates) != 2
            or any(type(r) is not Fraction for r in direct_rates)
            or type(witness_verified) is not bool or type(archive_clear) is not bool):
        return False
    return rate < min(direct_rates) or (witness_verified and archive_clear)
