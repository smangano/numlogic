"""M06 evaluator. Keep record metadata on this side of the observer boundary."""

from contextlib import ExitStack, contextmanager
import hashlib
from heapq import heappush, heappushpop
from io import BytesIO
import json
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from . import historical
from .historical_sample import DEADLINE, LARGE, SMALL, SPECIAL
from .historical_sweep import _step
from .manifest import runtime
from .observers import Budget, Transcript, _check_case, score
from .pairs import describe_pair
from .ranking import RANDOM_SEED, TIE_SEED, aggregate, probe_overlap, rank_scores, source_score
from .reports import exact_json
from .rules import Rule


SAMPLE_SEED, ID_SEED, SIDE_SEED = 1219, 121903, 121904
GALLERY_HALF = 32


def _paired_starts():
    """Four disjoint pairs per flipped input bit. Keep choice order stable."""
    starts = []
    rng = Random(SAMPLE_SEED)
    for bit in list(range(8)) * 4:
        mask = 1 << bit
        choices = [x for x in range(2, SMALL)
                   if not x & mask and x not in starts and (x | mask) not in starts]
        base = rng.choice(choices)
        starts.extend((base, base | mask))
    return tuple(starts)


SMALL_GRANT = Budget("small", _paired_starts(), SMALL, LARGE, DEADLINE)
PROBE_GRANT = Budget("probes", SPECIAL, SMALL, LARGE, DEADLINE)
GRANTS = (SMALL_GRANT, PROBE_GRANT)


def _load(mode, records):
    if mode in ("quick", "full") and records is None:
        stream = BytesIO()
        result = historical.replay(mode, records=stream)
        if not result["verified"]:
            raise ValueError("historical verification failed. Run " + result["replay"])
        data = stream.getvalue()
    elif mode is None and records is not None:
        data = Path(records).read_bytes()
    else:
        raise ValueError("choose --quick, --full or --records")
    # Verify before parsing or running a tree. Only the two M05 populations
    # qualify for these budgets, labels and specialized arithmetic.
    fingerprint = hashlib.sha256(data).hexdigest()
    for name, expected in historical.FINGERPRINTS.items():
        if expected["records"] == fingerprint and mode in (None, name):
            return name, [json.loads(line) for line in data.splitlines()]
    raise ValueError("expected the complete, unchanged M05 quick or full --records file")


def _assign(records):
    """Independent random handles and side order. No hash of a rule or label."""
    handles, order = Random(ID_SEED), Random(SIDE_SEED)
    cases = {}
    for record in records:
        case_id = f"{handles.getrandbits(64):016x}"
        if case_id in cases:
            raise ValueError("duplicate observation handle")
        cases[case_id] = (record, order.getrandbits(1))
    return cases


def _histories(rule, starts, ticks):
    step = _step(rule.expr)
    for seed in starts:
        states = [seed]
        for _ in range(ticks):
            states.append(step(states[-1]))
        yield tuple(states)


def collect(case_id, rules, grant, starts, ticks):
    """Check the requested scope before evaluating either member."""
    _check_case(case_id)
    if type(grant) is not Budget:
        raise ValueError("expected an observation budget")
    if type(rules) not in (tuple, list) or len(rules) != 2 or any(type(rule) is not Rule for rule in rules):
        raise ValueError("expected two rules")
    grant.authorize(starts, ticks)
    histories = tuple(tuple(_histories(rule, grant.starts, grant.ticks)) for rule in rules)
    return Transcript(case_id, grant, histories)


def _observe(transcript):
    result = score(transcript)
    sides = []
    for summary, histories in zip(result["summaries"], transcript.histories):
        # The first trace reaching this bit length is determined entirely
        # by permitted observations, never by an exact failure witness.
        trace = next(states for states in histories if max(states).bit_length() == summary["peak_bits"])
        sides.append({"summary": summary, "states": [str(x) for x in trace]})
    return {"id": transcript.case_id, "score": result["score"],
            "flagged": result["flagged"], "sides": sides}


def _measure(case_id, expressions, swap):
    parent, child = (Rule("Rule", expr) for expr in expressions)
    rules = (child, parent) if swap else (parent, child)
    observed = {g.access: _observe(collect(case_id, rules, g, g.starts, g.ticks)) for g in GRANTS}
    pair = describe_pair(parent, child)
    scores = {name: row["score"] for name, row in observed.items()}
    scores["source"] = source_score(parent, child, pair["edit"], SMALL)
    return observed, scores, pair["family_id"], pair["edit"]["kind"]


def _join(cases, scores, probe_results, families):
    """Freeze every ordering before reading the first exact verdict."""
    ranks = rank_scores(scores)
    rows = []
    for case_id in sorted(cases):
        record, swap = cases[case_id]
        family, kind = families[case_id]
        flagged, missed = probe_results[case_id]
        # Compare each member to M05 only after ranking. Equal totals could
        # otherwise hide a false positive assigned to the wrong pair.
        if (missed[::-1] if swap else missed) != record["probed"] or flagged != (missed[0] != missed[1]):
            raise ValueError(f"probe decision disagrees with M05 at pair {record['number']}")
        rows.append({"id": case_id, "number": record["number"], "family_id": family,
                     "edit_kind": kind, "parent_side": 1 + swap, "hit": record["first"].count(None) == 1,
                     "probe_flag": flagged, "scores": scores[case_id], "ranks": ranks[case_id]})
    return rows


def _header(grant, n):
    return {"format": "orbit-lab.observations.v1", "access": grant.access,
            "small_cutoff": grant.small_cutoff, "cutoff": grant.cutoff,
            "ticks": grant.ticks, "starts": list(grant.starts), "pool_size": n}


DEFINITIONS = {
    "small": "Absolute difference of max_descent on the 64 paired small starts.",
    "probes": "25 for a split on the 24 larger starts plus the absolute difference in miss counts.",
    "source": "1 if exactly one tree has a maximal constant subtree folding to at least 256, else 0.",
    "random": "Independent uniform shuffle of sorted handles. First rank is 1.",
    "selection": "Descending scores. Break ties with a common shuffled order of sorted handles. "
                 "Count hits in the first min(20, group size) within each group.",
    "top_1pct": "For overall and by_edit, also count hits in the first 1% of each group, rounded up.",
    "expected_top_hits": "At either cutoff, average over uniform tie orders. Count each selected "
                         "slot times its score level's hit fraction. Treat random as a single tie.",
    "auc": "Fraction of hit/non-hit comparisons won by the hit on raw score, counting ties half. "
           "Random gives the expectation 0.5. All values are null if either class is absent.",
    "probe_overlap": "Retrospective union of probe flags and the global small top 100. Extra hits "
                     "are probe-missed hits in that top 100. Average their count over small-score ties.",
    "descents": "Number of starts with a state strictly below the start by tick 32.",
    "descent_sum": "Sum of first descent ticks. Divide by descents for the successful-start mean, undefined at zero.",
    "max_descent": "Largest first descent time. A complete trace without descent counts as 33.",
    "peak_bits": "Largest bit length including the start and all states after descent or repeat. Zero has length 0.",
    "repeats": "Number of starts with any state repeated within that history, including tick 0.",
    "merges": "Unordered start pairs ending equal at tick 32, over all n*(n-1)/2 pairs.",
    "flip_pairs": "All unordered pairs of authorized starts differing at exactly one bit.",
    "flip_changes": "One-bit pairs with different outputs at tick 1, over flip_pairs, undefined at zero.",
    "trace": "First authorized history reaching that member's peak bit length. Includes ticks 0 through 32.",
    "gallery": "Per policy, take the 32 lowest opaque handles and the 32 highest scores among the rest. "
               "Resolve display ties by ascending handle. Use the full pool for every count and rank.",
    "costs": "Charge one rule position per member, one seed per start per position, and 32 ticks per seed. "
             "Exact label checks count distinct eligible pairs evaluated in M05, excluding repeated verification. "
             "No observer sees labels.",
}


def _costs(n):
    costs = {}
    for name, rules, starts in (("small", 2 * n, SMALL_GRANT.starts), ("probes", 2 * n, PROBE_GRANT.starts),
                                ("source", 2 * n, ()), ("random", 0, ())):
        queries = rules * len(starts)
        costs[name] = {"rules": rules, "starts": list(starts), "seeds": queries,
                       "ticks": queries * DEADLINE, "label_checks": 0}
    return costs


def _report(mode, reused, records, groups, rows):
    count = len(records)
    unique = len({exact_json(expr, compact=True) for record in records for expr in record["rules"]})
    return {
        "format": "orbit-lab.observer-report.v1", "mode": mode, "development_only": True,
        "pool": {"pairs": count, "rule_positions": 2 * count, "distinct_trees": unique,
                 "records_sha256": historical.FINGERPRINTS[mode]["records"]},
        "sampling": {"small_seed": SAMPLE_SEED, "handle_seed": ID_SEED, "side_seed": SIDE_SEED,
                     "random_seed": RANDOM_SEED, "tie_seed": TIE_SEED, "ticks": DEADLINE,
                     "small_cutoff": SMALL, "cutoff": LARGE, "gallery_per_policy": 2 * GALLERY_HALF},
        "costs": _costs(count),
        "evaluation": {"known_pair_labels": count, "known_rule_verdicts": 2 * count,
                       "new_pair_checks": 0 if reused else count,
                       "origin": "saved M05 records" if reused else "M05 replay"},
        "definitions": DEFINITIONS, "overall": groups["overall"], "by_edit": groups["by_edit"],
        "probe_overlap": probe_overlap(rows),
        "families": len(groups["by_family"]), "runtime": runtime(),
    }


def _write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


@contextmanager
def _writer(directory, name, header):
    """Stream the long arrays. Keep only a single case's numerical histories."""
    with (directory / f"{name}.json").open("x", encoding="utf-8") as output:
        output.write(exact_json(header)[:-1] + ', "rows": [\n')
        separator = ""

        def append(row):
            nonlocal separator
            output.write(separator + exact_json(row, compact=True))
            separator = ",\n"

        yield append
        output.write("\n]}\n")


class _Gallery:
    """Select display rows using one access level alone, before the label join."""

    def __init__(self):
        self.sample = []
        self.leaders = []

    def add(self, row):
        if len(self.sample) < GALLERY_HALF:
            self.sample.append(row)
        else:
            push = heappush if len(self.leaders) < GALLERY_HALF else heappushpop
            push(self.leaders, (row["score"], -int(row["id"], 16), row))

    def rows(self):
        return self.sample + sorted((r for _, _, r in self.leaders), key=lambda r: r["id"])


def _evaluate(directory, mode, records, reused):
    cases = _assign(records)
    gallery = directory / "gallery"
    gallery.mkdir()
    samples = {g.access: _Gallery() for g in GRANTS}
    scores, probe_results, families = {}, {}, {}
    with ExitStack() as stack:
        writers = {g.access: stack.enter_context(_writer(directory, g.access, _header(g, len(cases))))
                   for g in GRANTS}
        for case_id in sorted(cases):
            record, swap = cases[case_id]
            observed, scores[case_id], family, kind = _measure(case_id, record["rules"], swap)
            probes = observed["probes"]
            missed = [s["summary"]["descents"] < len(PROBE_GRANT.starts) for s in probes["sides"]]
            probe_results[case_id] = probes["flagged"], missed
            families[case_id] = family, kind
            for name, row in observed.items():
                writers[name](row)
                samples[name].add(row)
    selected = set()
    for g in GRANTS:
        with _writer(gallery, g.access, _header(g, len(cases))) as append:
            for row in samples[g.access].rows():
                append(row)
                selected.add(row["id"])
    rows = _join(cases, scores, probe_results, families)
    groups = aggregate(rows)
    totals = groups["overall"]
    expected = (80, 59, 2, 11, 121) if mode == "full" else (1, 1, 0, 0, 0)
    observed = tuple(totals[key] for key in ("hits", "probe_hits", "probe_false_positives",
                                            "source_hits", "source_false_positives"))
    if observed != expected:
        raise ValueError(f"historical observer control mismatch: {observed} vs {expected}")
    header = {"format": "orbit-lab.outcomes.v1", "pool_size": len(rows), "overall": totals}
    with _writer(directory, "outcomes", header) as append, _writer(gallery, "outcomes", header) as example:
        for row in rows:
            append(row)
            if row["id"] in selected:
                example(row)
    report = _report(mode, reused, records, groups, rows)
    _write(directory / "report.json", report)
    _write(directory / "families.json", groups["by_family"])
    return report


def run_observers(output, *, mode=None, records=None):
    """Measure a pinned population, publishing files only after all checks pass."""
    output = Path(output)
    if output.exists() or output.is_symlink() or not output.parent.is_dir():
        raise ValueError("use a new output directory in an existing parent directory")
    mode, pool = _load(mode, records)
    with TemporaryDirectory(prefix=".orbitlab-observe-", dir=output.parent) as work:
        directory = Path(work) / "run"
        directory.mkdir()
        report = _evaluate(directory, mode, pool, records is not None)
        directory.rename(output)
    return report
