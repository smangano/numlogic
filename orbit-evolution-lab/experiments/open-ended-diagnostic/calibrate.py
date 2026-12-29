"""Isolated D1 calibration only. No sampled outcomes, no learned state."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
from random import Random
import sys
import tempfile
from unittest.mock import patch

from diagnostic import SEEDS, Journal, cpu, disposition, dump, fitting, search
import probes
import proof
import syntax

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "orbit-lab"))
from orbitlab import scan
from oel import scanner


def relabel(src, dst):
    """All six transitions, including the entire zero tail, from every state."""
    for f in permutations(range(3)):
        if all(dst[2*f[q]+bit] == [f[src[2*q+bit][0]], src[2*q+bit][1]]
               for q in range(3) for bit in range(2)):
            yield f


def starts():
    codes = [1494, 14031, 18015, 26, 198, 5817, 39627]
    Random(SEEDS["calibration"]).shuffle(codes)
    rows = [scan.transitions(c) for c in codes]
    base = rows[codes.index(1494)]
    maps, zeros = {}, {}
    for code, table in zip(codes, rows):
        scanner.table(table)
        for f in relabel(table, base):
            assert code not in maps
            maps[code] = f
            zeros[code] = scanner.tick(table, 0)
            renamed = [[f.index(p), out] for q in f for p, out in base[2*q:2*q+2]]
            assert table == renamed
    assert {c: f[0] for c, f in maps.items()} == {1494: 0, 14031: 1, 18015: 2}
    assert zeros[14031] == 1 and zeros[18015] == 0
    return dict(shuffled=codes, maps=maps, at_zero=zeros)


def mean(forbidden):
    """Maximum mean over simple cycles of the proper-prefix automaton."""
    states = {w[:i] for w in forbidden for i in range(len(w))}
    def visit(root, trail, gain):
        for c, weight in zip("GHL", (1, 0, -1)):
            word = trail[-1] + c
            if any(word.endswith(w) for w in forbidden):
                continue
            nxt = max((s for s in states if word.endswith(s)), key=len)
            if nxt == root:
                yield Fraction(gain + weight, len(trail))
            elif nxt not in trail:
                yield from visit(root, trail + [nxt], gain + weight)
    return max(rate for s in states for rate in visit(s, [s], 0))


def injections():
    deps = [["GG"], ["GHG"], ["GG", "GHG"]]
    rates = [str(mean(d)) for d in deps]
    assert rates == ["1/2", "1", "1/3"]
    # Structural controls use a finite audit domain. These examples are
    # not additional D1 productions or empirical tests of new mathematics.
    domain = range(32)
    rival = lambda x: x if x != 17 else x+1
    first = next(x for x in domain if rival(x) != x)
    assert first == 17
    def independent(definition, conclusion):
        return not set(definition).intersection(conclusion)
    cases = dict(planted_rival=dict(first=first, independent=independent(
                    ["base", "exception"], ["base"])),
                 circular_family=dict(definition="members satisfying the claim",
                                      independent=independent(["law"], ["law"])))
    assert not any(r["independent"] for r in cases.values())
    assert independent(["transition"], ["law"])
    t = ("S", 0, -1, "-", "=", "vA1x", "vA0x")
    assert syntax.canonical(t) == syntax.canonical((*t[:-2], t[-1], t[-2]))
    # A true identity, its reversal, a contradiction in the premise, and
    # a direct consequence of length n+2 minus one discarded position.
    assert not any(x % 2 == 0 and x % 2 == 1 for x in domain)
    controls = proof.controls()
    tables = controls["tables"]
    truth = tuple(controls["cases"][0]["claim"])
    beyond = tuple(controls["cases"][3]["claim"])
    for rows in tables:
        assert all(scanner.tick(rows, x).bit_length() <= x.bit_length()+1 for x in domain)
    states = [search(beyond, tables)[0]]
    with patch.object(proof, "produce", side_effect=ValueError("injected translation fault")):
        states.append(search(truth, tables)[0])
    states.extend([search(truth, tables, limit=0)[0], search(truth, tables, dispatch=False)[0]])
    assert states == ["unsupported", "translation_failed", "exhausted", "not_dispatched"]
    rows = [[0, 0], [1, 0], [2, 0], [1, 0], [2, 0], [0, 1]]
    pool = probes.Pool([rows], 171)
    claim = ("S", 0, -1, "-", "=", "vA5x", "0")
    fit = pool.screen(claim, "fit")
    challenge = pool.screen(claim, "challenge")
    assert disposition(fit) == "passed" and disposition(challenge) == "four"
    assert probes.violates([rows], claim, *challenge["witness"])
    cases["coincidence"] = dict(table=rows, claim=claim, seed=171, fit=fit, challenge=challenge)
    return dict(statuses=states, dependencies=[dict(bans=d, maximum=r) for d, r in zip(deps, rates)],
                cases=cases, reversal="alias", even_and_odd="vacuous",
                at_most_one_extra_bit="interpreter", checker=controls)


def timing(directory):
    # Cold starts. All three use retired or synthetic tables exclusively.
    rows = [scan.transitions(c) for c in (26, 198, 5817, 39627, 1494, 14031, 18015)]
    rows.extend(proof.controls()["tables"])
    rows.append([[0, 0]] * 6)
    measurements = []
    for first in (5, 13, 19):
        totals = defaultdict(Counter)
        start = cpu()
        pool = probes.Pool(rows, SEEDS["calibration"])
        ledger = Journal(directory / f"{first}.gz")
        fitting(pool, ledger, totals, rows, float("inf"), max_raw=12000, first=first)
        ledger.close()
        elapsed = cpu()-start
        raw = sum(r["raw"] for r in totals.values())
        tests = sum(r["distinct"]-r["discard"] for r in totals.values())
        assert raw == 12000
        measurements.append(dict(first=first, raw=raw, tests=tests, seconds=elapsed,
                                 proposals_per_second=raw/elapsed))
    return measurements


def forecast(n, measurements):
    counts = syntax.census(n)
    cumul = [sum(sum(counts[s][:c+1]) for s in "SPT") for c in range(syntax.CAP+1)]
    rates = [r["proposals_per_second"] for r in measurements]
    return dict(census=counts, cumulative=cumul, controls=measurements,
                throughput=[min(rates), max(rates)],
                last_level=[max(i for i, count in enumerate(cumul) if count <= r*1797)
                            for r in (min(rates), max(rates))])


def calibrate(n):
    initial = cpu()
    result = dict(starts=starts(), injections=injections(), grammar=syntax.validate(n))
    with tempfile.TemporaryDirectory() as tmp:
        result["forecast"] = forecast(n, timing(Path(tmp)))
    result["cpu"] = cpu()-initial
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    dump(Path(sys.argv[1]), calibrate(10))
