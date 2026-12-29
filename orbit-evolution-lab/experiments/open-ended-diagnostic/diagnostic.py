"""D1 one-shot supervisor. Run once from this directory. See RUN.md."""
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import platform
from random import Random
import resource
import sys
import time

import probes
import proof
import syntax


HERE = Path(__file__).resolve().parent
SEEDS = dict(syntax=29001, probes=29002, challenge=29003, proof=29004,
             review=29005, shuffle=29006, calibration=29007)
BUDGET = (1800, 900, 900)
LIMIT = 2048
RESERVE = 3  # for closing a phase, never reassigned
SCOPES = "SPT"


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + children.ru_utime + children.ru_stime


def dump(path, obj):
    with path.open("x") as out:
        json.dump(obj, out, indent=2, sort_keys=True, allow_nan=False)
        out.write("\n")


def digest(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def lines(path):
    with gzip.open(path, "rt") as f:
        for line in f:
            yield json.loads(line)


class Journal:
    """Append only. Hash the actual compressed bytes when the file closes."""

    def __init__(self, path):
        self.path = path
        self.file = gzip.GzipFile(str(path), "xb", compresslevel=1, mtime=0)
        self.encode = json.JSONEncoder(separators=(",", ":"), allow_nan=False).encode

    def write(self, *event):
        self.file.write(self.encode(event).encode() + b"\n")

    def close(self):
        self.file.close()
        return digest(self.path)


def disposition(screen):
    failures = screen["failures"]
    if failures:
        if not screen["replayed"]:
            raise RuntimeError("unreplayed counterexample")
        if failures >= 4:
            return "four"
        return "near" if screen["complete"] else "partial_failure"
    return "passed" if screen["complete"] else "partial"


def fitting(pool, ledger, totals, tables, deadline, cap=syntax.CAP, max_raw=None, first=5):
    aliases = {}
    survivors = []
    count = 0
    stream = syntax.generate(len(tables), SEEDS["syntax"], cap, first=first)
    while count != max_raw and cpu() < deadline:
        item = next(stream, None)
        if item is None:
            break
        cost, claim = item
        count += 1
        ledger.write(count, cost, claim)  # first event precedes every filter
        tally = totals[cost, claim[0]]
        tally["raw"] += 1
        if claim[4] == "=" and claim[-2] != claim[-1]:
            normal = syntax.canonical(claim)
            first = aliases.pop(normal, None)
            if first is not None:
                ledger.write(count, "alias", first)
                tally["alias"] += 1
                continue
            aliases[normal] = count
        tally["distinct"] += 1
        reason = syntax.discard(claim)
        if reason:
            ledger.write(count, "discard", reason)
            tally["discard"] += 1
            continue
        result = pool.screen(claim, "fit")
        ledger.write(count, "fit", result)
        outcome = disposition(result)
        tally["fit_" + outcome] += 1
        if outcome == "passed":
            survivors.append((count, cost, claim))
    return survivors


def challenge(pool, ledger, totals, survivors, deadline):
    Random(SEEDS["challenge"]).shuffle(survivors)
    waiting = []
    for i, cost, claim in survivors:
        if cpu() >= deadline:
            break
        result = pool.screen(claim, "challenge")
        ledger.write(i, "challenge", result)
        tally = totals[cost, claim[0]]
        outcome = disposition(result)
        tally["challenge_" + outcome] += 1
        if outcome == "passed":
            waiting.append((i, cost, claim))
    return waiting


def search(claim, tables, dispatch=True, limit=LIMIT):
    """Final search classification is separate from coverage."""
    if not proof.applicable(claim):
        return "unsupported", None
    if not dispatch:
        return "not_dispatched", None
    try:
        candidate = proof.produce(claim, tables, limit)
    except (ValueError, IndexError) as error:
        return "translation_failed", str(error)
    if candidate["kind"] == "exhausted":
        return "exhausted", candidate
    if candidate["kind"] == "proof":
        ok = proof.verify(claim, tables, candidate["certificate"])
        return ("universal" if ok else "failed_replay"), candidate
    if candidate["kind"] != "counterexample":
        raise RuntimeError("scope disagreement")
    ok = probes.violates(tables, claim, candidate["x"], candidate["y"])
    return ("refuted" if ok else "failed_replay"), candidate


def alternatives(tables, claim):
    # Substitute a table outside the original scope in precisely one role.
    scope, a, b, *predicate = claim
    def bind(u, v):
        if scope != "T" or u < v:
            return (scope, u, v, *predicate)
        # Express a reversed substitution in the grammar's A < B order.
        def swap(term):
            if len(term) == 1 or term[-2] == "0":
                return term
            return term[:-3] + ("A" if term[-3] == "B" else "B") + term[-2:]
        return scope, v, u, *predicate[:2], swap(predicate[2]), swap(predicate[3])
    for k in range(len(tables)):
        if k not in (a, b):
            yield bind(k, b)
            if scope == "T":
                yield bind(a, k)


def checking(pool, ledger, totals, waiting, tables, deadline, stop):
    Random(SEEDS["proof"]).shuffle(waiting)
    tasks = []
    for i, cost, claim in waiting:
        if cpu() >= deadline:
            break
        applicable = proof.applicable(claim)
        status = "available" if applicable else "unsupported"
        ledger.write(i, "scope", status)
        totals[cost, claim[0]][status] += 1
        if applicable:
            tasks.append((i, cost, claim))
    for i, cost, claim in tasks:
        if cpu() >= deadline:
            break
        verdict, evidence = search(claim, tables)
        ledger.write(i, verdict, evidence)
        tally = totals[cost, claim[0]]
        tally["attempted"] += 1
        tally[verdict] += 1
        if verdict == "failed_replay":
            return "broken_replay", i
        if verdict != "universal":
            continue
        for other in alternatives(tables, claim):
            if cpu() >= deadline:
                ledger.write(i, "contrast_incomplete")
                return None
            outcome = pool.screen(other, "contrast")
            ledger.write(i, "contrast", other, outcome)
            if disposition(outcome) in ("near", "four", "partial_failure"):
                tally["contrasted"] += 1
                reason = stop(claim)
                if reason:
                    ledger.write(i, "pause", reason)
                    return reason, i
                break
        else:
            ledger.write(i, "no_contrast")
    return None


def coverage(row):
    s = row.get("challenge_passed", 0)
    available, unsupported = row.get("available", 0), row.get("unsupported", 0)
    unknown = s - available - unsupported
    if unknown < 0:
        raise ValueError("too many coverage records")
    return dict(S=s, U=unsupported, available=available, unknown=unknown,
                lower=unsupported / s if s else None,
                upper=(unknown+unsupported) / s if s else None)


def finalize(row):
    row = Counter(row)
    row["no_challenge"] = row["fit_passed"] - sum(v for k, v in row.items()
                                                  if k.startswith("challenge_"))
    row["not_dispatched"] = row["available"] - row["attempted"]
    if min(row.values(), default=0) < 0:
        raise ValueError("negative count")
    if row["raw"] != row["alias"] + row["distinct"]:
        raise ValueError("alias accounting")
    final = sum(v for k, v in row.items() if k in (
        "discard", "no_challenge", "unsupported", "not_dispatched",
        "translation_failed", "exhausted", "universal", "failed_replay", "refuted")
        or k.startswith(("fit_", "challenge_")) and not k.endswith("_passed"))
    if row["distinct"] != final + coverage(row)["unknown"]:
        raise ValueError("unreconciled results")
    return dict(row, coverage=coverage(row))


def summary(totals, n):
    forecast = syntax.census(n)
    visited = []
    overall = Counter()
    reached = {}
    for scope in SCOPES:
        for cost in range(1, syntax.CAP + 1):
            row = totals[cost, scope]
            expected = forecast[scope][cost]
            if row["raw"] > expected:
                raise ValueError("visited more syntax than exists")
            overall.update(row)
            if expected:
                visited.append(dict(cost=cost, scope=scope, expected=expected, **finalize(row)))
            if row["raw"] < expected:
                reached.setdefault(scope, cost-1)
        reached.setdefault(scope, syntax.CAP)
    through = min(reached.values())
    next_rows = [r for r in visited if r["cost"] == through+1]
    fraction = (sum(r.get("raw", 0) for r in next_rows) / sum(r["expected"] for r in next_rows)
                if next_rows else None)
    return dict(overall=finalize(overall), visited=visited, completed=reached,
                through=through, next_fraction=fraction)


def run(out, tables, stop_factory, manifest, budgets=BUDGET, cap=syntax.CAP):
    # First phase includes interpreter startup, imports and launch checks.
    start, wall = 0, time.monotonic()
    out.mkdir(exist_ok=False)
    totals = defaultdict(Counter)
    pool = probes.Pool(tables, SEEDS["probes"])
    history, reason = [], None
    for phase, budget in zip(("fit", "challenge", "check"), budgets, strict=True):
        ledger = Journal(out / (phase + ".jsonl.gz"))
        deadline = start + budget - RESERVE
        if phase == "fit":
            queue = fitting(pool, ledger, totals, tables, deadline, cap)
        elif phase == "challenge":
            queue = challenge(pool, ledger, totals, queue, deadline)
        else:
            reason = checking(pool, ledger, totals, queue, tables, deadline, stop_factory())
        checksum = ledger.close()
        end = cpu()
        record = dict(phase=phase, budget=budget, seconds=end-start, sha256=checksum,
                      wall_elapsed=time.monotonic()-wall)
        history.append(record)
        print(json.dumps(record), flush=True)
        if end-start > budget:
            reason = ("overrun", phase)
            break
        start = end
    result = dict(manifest=manifest, phases=history, stop=reason, probes=pool.stats(),
                  **summary(totals, len(tables)))
    dump(out / "summary.json", result)
    # The final receipt separately accounts for closing the summary.
    end = cpu()
    ok = (end <= sum(budgets) and end-start + history[-1]["seconds"] <= budgets[-1]
          and not (reason and reason[0] in ("overrun", "broken_replay")))
    receipt = dict(valid=ok, cpu=end, wall=time.monotonic()-wall,
                   summary=digest(out / "summary.json"), stop=reason)
    dump(out / "receipt.json", receipt)
    print(json.dumps({**receipt, "stop": reason and reason[0]}), flush=True)
    if not ok or cpu() > sum(budgets):
        raise RuntimeError("invalid run")
    return result


def launch(out, private):
    from custodian import stop_service
    if not __debug__ or sys.version_info < (3, 11):
        raise RuntimeError("use Python 3.11+ with assertions enabled")
    manifest = json.loads((HERE / "manifest.json").read_text())
    seals = manifest["seals"]
    if len({seals[k]["sha256"] for k in ("codex", "claude", "reference")}) != 3:
        raise ValueError("independent commitments required")
    for name in ("codex", "reference"):
        if digest(private / (name + ".json")) != seals[name]["sha256"]:
            raise ValueError("private seal mismatch")
    if (private / "claude.json").exists() and digest(private / "claude.json") != seals["claude"]["sha256"]:
        raise ValueError("Claude seal mismatch")
    # Validate locally held seals before launching. Keep the keys out of
    # the explorer. No private data participates in selection or scoring.
    stop_service(private, seals)
    if manifest["environment"]["python"] != platform.python_version():
        raise RuntimeError("interpreter changed")
    for filename, expected in manifest["files"].items():
        if digest(HERE / filename) != expected:
            raise ValueError("changed since freeze: " + filename)
    if not manifest["controls_passed"] or not seals["claude"]["board_commit"]:
        raise RuntimeError("missing gate")
    tables = json.loads((HERE / "tables.json").read_text())
    # A failed launch after passing the gates also consumes this attempt.
    with (private / "started").open("x") as stamp:
        print(time.time(), file=stamp)
    run(out, tables, lambda: stop_service(private, seals), digest(HERE / "manifest.json"))


if __name__ == "__main__":
    launch(*map(Path, sys.argv[1:]))
