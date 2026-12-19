"""One local SQLite database per run. Only a full batch advances its cursor."""

import sqlite3
from contextlib import closing, contextmanager
from pathlib import Path

from .analysis import analyze
from .manifest import EXPORT_FORMAT, RunPlan, _counter, digest, read_json, runtime
from .reports import analysis_report, exact_json
from .rules import Rule

SCHEMA_VERSION = 1


@contextmanager
def _connect(path, *, readonly=False):
    # mode=rw refuses missing files and allows SQLite to roll back a hot
    # journal after a crash. Prevent application writes on the reader itself.
    url = Path(path).resolve().as_uri() + "?mode=rw"
    with closing(sqlite3.connect(url, uri=True)) as db:
        db.row_factory = sqlite3.Row
        if readonly:
            db.execute("PRAGMA query_only=ON")
            db.execute("BEGIN")  # Read the checkpoint, rows and totals from one snapshot.
        yield db


def _initialize(db, manifest):
    with db:
        db.execute("BEGIN IMMEDIATE")
        db.execute(f"PRAGMA user_version = {SCHEMA_VERSION}")
        db.execute("""CREATE TABLE run (
            id INTEGER PRIMARY KEY CHECK(id=1), manifest TEXT NOT NULL, sha256 TEXT NOT NULL,
            next_index INTEGER NOT NULL CHECK(next_index >= 0),
            status TEXT NOT NULL CHECK(status IN ('running','paused','failed','complete')),
            error TEXT)""")
        db.execute("""CREATE TABLE proposals (
            position INTEGER PRIMARY KEY CHECK(position >= 0),
            pair_id TEXT NOT NULL, family_id TEXT NOT NULL,
            eligibility TEXT NOT NULL CHECK(eligibility IN ('eligible','rejected','unchecked','unresolved')),
            outcome TEXT NOT NULL CHECK(outcome IN ('one_pass','both_pass','both_fail','inconclusive')),
            hit INTEGER CHECK(hit IN (0,1)), report TEXT NOT NULL, sha256 TEXT NOT NULL)""")
        db.execute("CREATE INDEX results ON proposals(eligibility, outcome, hit)")
        db.execute("INSERT INTO run VALUES(1, ?, ?, 0, 'running', NULL)",
                   (exact_json(manifest, compact=True), digest(manifest)))


def _read(db, *, check_positions=True):
    version = db.execute("PRAGMA user_version").fetchone()[0]
    if version != SCHEMA_VERSION:
        raise ValueError(f"unsupported run schema {version}, expected {SCHEMA_VERSION}")
    row = db.execute("SELECT * FROM run WHERE id=1").fetchone()
    if row is None:
        raise ValueError("missing run checkpoint")
    manifest = read_json(row["manifest"])
    if digest(manifest) != row["sha256"]:
        raise ValueError("stored manifest checksum mismatch")
    plan = RunPlan.from_manifest(manifest)
    cursor = row["next_index"]
    if (cursor > plan.count or (cursor < plan.count and cursor % plan.batch_size) or
            (row["status"] == "complete") != (cursor == plan.count)):
        raise ValueError("inconsistent run checkpoint")
    if check_positions:
        n, end = db.execute("SELECT count(*), max(position) FROM proposals").fetchone()
        if n != cursor or (n and end != cursor - 1):
            raise ValueError("proposal positions disagree with checkpoint")
    return row, manifest, plan


def _eligibility(baseline):
    if baseline is None:
        return "unchecked"
    if "fail" in (baseline["parent"], baseline["child"]):
        return "rejected"
    return "eligible" if baseline["outcome"] == "both_pass" else "unresolved"


def _summary(db):
    row, manifest, _ = _read(db)
    counts = dict(proposals=row["next_index"], eligible=0, rejected=0, unresolved=0,
                  unchecked=0, hits=0, outcomes=dict(both_pass=0, both_fail=0, one_pass=0, inconclusive=0))
    for category, outcome, n, hits in db.execute("""
            SELECT eligibility, outcome, count(*), sum(hit) FROM proposals GROUP BY eligibility, outcome"""):
        counts[category] += n
        counts["outcomes"][outcome] += n
        counts["hits"] += hits or 0
    return {"format": "orbit-lab.run.v1", "schema_version": SCHEMA_VERSION, "manifest": manifest,
            "status": row["status"], "error": row["error"], "next_index": row["next_index"],
            "counts": counts}


def inspect_run(path):
    """Report durable progress even for an interrupted or failed run."""
    with _connect(path, readonly=True) as db:
        return _summary(db)


def _envelope(manifest, index, report):
    return {"format": EXPORT_FORMAT, "manifest": manifest, "index": index, "comparison": report}


def _projection(report):
    pair = report["pair"]
    return (pair["pair_id"], pair["family_id"], _eligibility(report["baseline"]),
            report["outcome"], report["hit"])


def _insert(db, manifest, index, report):
    # Commit the original export checksum, but keep no state arrays in SQLite.
    checksum = digest(_envelope(manifest, index, report))
    for focus in report["focus"].values():
        del focus["trace"]
    db.execute("INSERT INTO proposals VALUES(?, ?, ?, ?, ?, ?, ?, ?)",
               (index, *_projection(report), exact_json(report, compact=True), checksum))


def _advance(db, manifest, plan, start, max_batches):
    stop = plan.count if max_batches is None else min(plan.count, start + max_batches * plan.batch_size)
    with db:
        db.execute("UPDATE run SET status='running', error=NULL WHERE id=1")
    try:
        for first in range(start, stop, plan.batch_size):
            end = min(first + plan.batch_size, stop)
            status = "complete" if end == plan.count else "paused" if end == stop else "running"
            with db:
                db.execute("BEGIN IMMEDIATE")
                for index in range(first, end):
                    _insert(db, manifest, index, plan.evaluate(index))
                db.execute("UPDATE run SET next_index=?, status=? WHERE id=1", (end, status))
    except (Exception, KeyboardInterrupt) as exc:
        # The batch transaction has already rolled back. A hard process exit
        # instead leaves 'running' and the same last committed next_index.
        status = "paused" if isinstance(exc, KeyboardInterrupt) else "failed"
        with db:
            db.execute("UPDATE run SET status=?, error=? WHERE id=1 AND status='running'",
                       (status, f"{type(exc).__name__}: {exc}"))
        raise
    return _summary(db)


def start_run(path, plan: RunPlan, *, max_batches=None):
    """Start a new run, refusing to replace even an empty existing file."""
    if max_batches is not None:
        _counter(max_batches, "max_batches", 1)
    manifest = plan.manifest()
    Path(path).touch(exist_ok=False)
    with _connect(path) as db:
        _initialize(db, manifest)
        return _advance(db, manifest, plan, 0, max_batches)


def resume_run(path, *, max_batches=None, **expected):
    """Use the saved plan. Optional RunPlan fields are assertions, never overrides."""
    if max_batches is not None:
        _counter(max_batches, "max_batches", 1)
    with _connect(path) as db:
        row, manifest, plan = _read(db)
        for key, value in expected.items():
            if (key not in vars(plan) or type(value) is not type(getattr(plan, key))
                    or value != getattr(plan, key)):
                field = "source rules or generator configuration" if key == "source" else key
                raise ValueError(f"incompatible {field} for the saved run")
        current = runtime()
        if manifest["code"]["source_sha256"] != current["code"]["source_sha256"]:
            raise ValueError("incompatible driver source, restore the original Orbit Lab code")
        if manifest["interpreter"] != current["interpreter"]:
            raise ValueError(f"incompatible interpreter, use {manifest['interpreter']}")
        if row["status"] == "complete":
            return _summary(db)
        return _advance(db, manifest, plan, row["next_index"], max_batches)


def export_pair(path, index):
    """Restore just two prefixes and check them against the original full report."""
    _counter(index, "index")
    with _connect(path, readonly=True) as db:
        checkpoint, manifest, plan = _read(db, check_positions=False)
        if index >= checkpoint["next_index"]:
            raise ValueError("proposal index has not been committed")
        row = db.execute("SELECT * FROM proposals WHERE position=?", (index,)).fetchone()
    if row is None:
        raise ValueError("missing proposal below the run checkpoint")
    try:
        report = read_json(row["report"])
        if _projection(report) != tuple(row[k] for k in ("pair_id", "family_id", "eligibility", "outcome", "hit")):
            raise ValueError("stored proposal columns disagree with comparison")
        for side in ("parent", "child"):
            rule = Rule.from_json(exact_json(report["pair"][side]))
            saved = report["focus"][side]
            result = analyze(rule.step, int(saved["seed"]), plan.deadline, horizon=plan.horizon,
                             max_bits=plan.max_bits, max_steps=plan.max_steps)
            saved["trace"] = analysis_report(rule.name, result, include_trace=True)["trace"]
    except (KeyError, TypeError) as exc:
        raise ValueError(f"invalid stored proposal at index {index}") from exc
    payload = _envelope(manifest, index, report)
    if digest(payload) != row["sha256"]:
        raise ValueError("reconstructed export differs from original proposal")
    return {**payload, "sha256": row["sha256"]}
