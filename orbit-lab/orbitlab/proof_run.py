"""Unattended M10 measurements. Checkpoint complete scanners, publish reports last."""

import hashlib
import json
import math
import os
import platform
import sqlite3
import tempfile
from contextlib import closing, ExitStack
from pathlib import Path
from statistics import median
from time import monotonic, process_time

from . import proof_data as data
from . import proof_search as backend

ROOT = Path(__file__).resolve().parents[2]


def digest(value):
    return hashlib.sha256(json.dumps(value, allow_nan=False, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(directory, name, value):
    with tempfile.NamedTemporaryFile(mode="w", dir=directory, encoding="utf-8",
                                     suffix=".tmp", delete=False) as out:
        json.dump(value, out, allow_nan=False, sort_keys=True, separators=(",", ":"))
        out.write("\n")
    os.replace(out.name, directory / name)


def read(directory, name):
    return json.loads((directory / name).read_text(encoding="utf-8"))


def versions():
    files = [Path(__file__), Path(data.__file__), Path(data.scan.__file__),
             Path(backend.__file__), *backend.source_files()]
    return {"python": platform.python_version(), "system": platform.platform(),
            "machine": platform.machine(),
            "sources": {str(f.relative_to(ROOT)): file_hash(f) for f in files}}


def checked_artifacts(row, folder):
    for method in data.METHODS:
        attempt = row[method]
        if attempt["status"] == "checked":
            expected = "proofs/Proof" + attempt["sha256"] + ".lean"
            path = (folder / attempt["proof"]).resolve()
            if (attempt["proof"] != expected or not path.is_relative_to(folder)
                    or file_hash(path) != attempt["sha256"]):
                raise ValueError(f"proof artifact changed for {row['code']} {method}")


def calibrate(work):
    samples = {}
    for code in data.CONTROLS:
        attempts = [backend.control(code, work, 60.0) for _ in range(5)]
        for attempt in attempts:
            if attempt["status"] != "checked":
                raise ValueError(f"calibration failed on {code}: {attempt}")
        samples[str(code)] = attempts
    limit = 2 * max(median(a["seconds"] for a in series) for series in samples.values())
    return {"budget_seconds": limit, "controls": samples}


def measure(entry, work, budget):
    start = process_time()
    passed = backend.width_pass(entry["code"])
    row = dict(entry, width_pass=passed, width_seconds=process_time() - start)
    if not passed:
        row.update(data.observe(entry["code"]))
        for method in data.METHODS:
            result = backend.search(entry["code"], method, work, budget)
            if result["status"] == "error":
                write(work, f"error-{entry['code']}-{method}.json", result)
                raise ValueError(f"proof attempt failed for {entry['code']} {method}: {result}")
            row[method] = result
        data.validate_labels([row], budget)
        checked_artifacts(row, work)
    if entry["split"] == "controls" and (passed or row[data.CONTROLS[entry["code"]]]["status"] != "checked"):
        raise ValueError(f"control {entry['code']} failed at {budget} CPU seconds")
    return row


def collect(db, work, entries, budget, max_new):
    # One transaction per scanner. An interrupted partial attempt is run again.
    rows = []
    for entry in entries:
        code = entry["code"]
        saved = db.execute("SELECT body, hash FROM measurements WHERE code = ?", (code,)).fetchone()
        if saved is None:
            if max_new == 0:
                break
            row = measure(entry, work, budget)
            with db:
                db.execute("INSERT INTO measurements VALUES (?, ?, ?)",
                           (code, json.dumps(row, allow_nan=False), digest(row)))
            if max_new is not None:
                max_new -= 1
        else:
            row = json.loads(saved[0])
            if digest(row) != saved[1] or any(row[k] != v for k, v in entry.items()):
                raise ValueError("checkpoint changed or family split mismatch")
            if not row["width_pass"]:
                checked_artifacts(row, work)
        rows.append(row)
    return rows


def records(rows):
    return [r for r in rows if not r["width_pass"]]


def write_measurements(folder, rows):
    signals = [{k: r[k] for k in ("code", "signals", "costs")} for r in records(rows)]
    attempts = [{k: v for k, v in r.items() if k not in ("signals", "costs")} for r in rows]
    write(folder, "features.json", {"format": "orbit-lab.proof-features.v1", "rows": signals})
    write(folder, "attempts.json", {"format": "orbit-lab.proof-attempts.v1", "rows": attempts})


def load_development(folder):
    """Read the two measurement files without executing saved code or loading pickles."""
    complete = read(folder, "complete.json")
    for name in ("manifest.json", "features.json", "attempts.json", "selection.json"):
        if file_hash(folder / name) != complete["sha256"][name]:
            raise ValueError(f"changed development file {name}")
    manifest = read(folder, "manifest.json")
    if manifest["phase"] != "development":
        raise ValueError("expected a completed development run")
    expected = [e for e in data.population() if e["split"] == "development"]
    rows = read(folder, "attempts.json")["rows"]
    if [{k: r[k] for k in ("code", "family", "rule", "split")} for r in rows] != expected:
        raise ValueError("development split mismatch")
    features = read(folder, "features.json")["rows"]
    residual = records(rows)
    if [r["code"] for r in features] != [r["code"] for r in residual]:
        raise ValueError("unaligned features")
    for row, f in zip(residual, features):
        row.update(signals=f["signals"], costs=f["costs"])
        checked_artifacts(row, folder)
    data.validate_labels(residual, manifest["budget_seconds"])
    return manifest, rows, read(folder, "selection.json")


def _publish(folder, manifest, rows, training=None, locked=None):
    from .proof_models import compare

    residual = records(rows)
    budget, phase = manifest["budget_seconds"], manifest["phase"]
    data.validate_labels(residual, budget)
    predictions, selection, scores = [], {}, {}
    if phase != "controls":
        predictions, selection, scores = compare(residual, budget, manifest["ensembles"],
                                                  training=training, locked=locked)
    write_measurements(folder, rows)
    write(folder, "predictions.json", {"format": "orbit-lab.predictions.v1", "rows": predictions})
    write(folder, "selection.json", selection)
    report = {"format": "orbit-lab.proof-report.v1", "phase": phase,
              "budget_seconds": budget, "overlap": data.overlap(residual),
              "rows": [{k: r[k] for k in ("code", "family", "split", "C", "P")} for r in residual],
              "width": {"tested": len(rows), "passed": len(rows) - len(residual),
                        "seconds": sum(r["width_seconds"] for r in rows)},
              "label_seconds": sum(r[m]["seconds"] for m in data.METHODS for r in residual),
              "observation_seconds": sum(sum(r["costs"].values()) for r in residual),
              "policies": {}, **scores}
    write(folder, "report.json", report)
    hashes = {name: file_hash(folder / name) for name in (
        "manifest.json", "features.json", "attempts.json", "selection.json", "predictions.json", "report.json")}
    write(folder, "complete.json", {"format": "orbit-lab.proof-complete.v1", "sha256": hashes})
    summary = {k: v for k, v in report.items() if k in (
        "phase", "budget_seconds", "overlap", "width", "label_seconds", "observation_seconds",
        "training_seconds", "diagnostic", "comparison")}
    summary["first_hits"] = {k: p["first_hits"] for k, p in report["policies"].items()}
    return summary


def fit(folder, output, ensembles):
    """Refit on a completed development measurement, never the reserved partition."""
    folder, output = folder.resolve(), output.resolve()
    manifest, rows, _ = load_development(folder)
    output.mkdir(parents=True, exist_ok=False)
    from .proof_models import model_version
    manifest = dict(manifest, ensembles=ensembles, reused=file_hash(folder / "complete.json"),
                    model=model_version(ensembles))
    for row in records(rows):
        for m in data.METHODS:
            if row[m]["status"] == "checked":
                path = Path(row[m]["proof"])
                (output / path).parent.mkdir(parents=True, exist_ok=True)
                with (output / path).open("xb") as target:
                    target.write((folder / path).read_bytes())
    write(output, "manifest.json", manifest)
    return _publish(output, manifest, rows)


def run(folder, *, phase=None, seconds=None, ensembles=None, resume=False,
        evaluate=None, max_new=None):
    from .proof_models import model_version, validate_lock

    folder = folder.resolve()
    if seconds is not None and not 0 < seconds < math.inf:
        raise ValueError("use a finite positive CPU budget")
    if resume:
        if any(v is not None for v in (phase, seconds, ensembles, evaluate)):
            raise ValueError("--resume uses the saved options")
        if (folder / "complete.json").exists():
            raise ValueError("run already complete")
        config = read(folder, "config.json")
        if config["versions"] != versions():
            raise ValueError("measurement sources or runtime changed")
    else:
        if evaluate and any(v is not None for v in (phase, seconds, ensembles)):
            raise ValueError("--evaluate uses a frozen development configuration")
        config = {"phase": "evaluation" if evaluate else phase or "controls", "seconds": seconds,
                  "development": str(evaluate.resolve()) if evaluate else None,
                  "ensembles": bool(ensembles), "versions": versions()}
    phase = config["phase"]
    training, locked, parent_hash = None, None, None
    if phase == "evaluation":
        parent = Path(config["development"])
        source, training_rows, locked = load_development(parent)
        training = records(training_rows)
        if source["versions"] != config["versions"]:
            raise ValueError("use the same measurement sources and host as development")
        parent_hash = file_hash(parent / "complete.json")
        config.update(ensembles=source["ensembles"], seconds=source["budget_seconds"])
        validate_lock(locked, config["ensembles"])
    algo = model_version(config["ensembles"])
    population = data.population()
    entries = ([dict(e, split="controls") for e in population if e["code"] in data.CONTROLS]
               if phase == "controls" else [e for e in population if e["split"] == phase])
    if not resume:
        folder.mkdir(parents=True, exist_ok=False)
        write(folder, "config.json", config)
    # Serialize access to the job. SQLite transactions protect completed rows.
    import fcntl
    with ExitStack() as stack:
        lock = stack.enter_context((folder / "job.lock").open("a"))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if (folder / "complete.json").exists():
            raise ValueError("run already complete")
        db = stack.enter_context(closing(sqlite3.connect(folder / "state.sqlite")))
        started = monotonic()
        try:
            setup = backend.prepare(folder)
            stack.callback(backend.close)
        except RuntimeError as exc:
            raise ValueError(f"Lean preparation failed: {exc}") from exc
        setup_seconds = monotonic() - started
        manifest = {"format": "orbit-lab.proof-manifest.v1", **config, "model": algo,
                    "population": population, "population_sha256": digest(population),
                    "parent_sha256": parent_hash, "setup": setup}
        if (folder / "manifest.json").exists():
            saved = read(folder, "manifest.json")
            if any(saved.get(k) != v for k, v in manifest.items()):
                raise ValueError("resume manifest mismatch")
            manifest = saved
        else:
            if config["seconds"] is None:
                calibration = calibrate(folder)
            else:
                calibration = {"budget_seconds": config["seconds"], "controls": {}}
            manifest.update(calibration, setup_elapsed=setup_seconds)
            write(folder, "manifest.json", manifest)
        db.execute("CREATE TABLE IF NOT EXISTS measurements "
                   "(code INTEGER PRIMARY KEY, body TEXT, hash TEXT)")
        db.execute("CREATE TABLE IF NOT EXISTS settings (hash TEXT)")
        stored = db.execute("SELECT hash FROM settings").fetchone()
        if stored is None:
            with db:
                db.execute("INSERT INTO settings VALUES (?)", (digest(manifest),))
        elif stored[0] != digest(manifest):
            raise ValueError("checkpoint manifest changed")
        rows = collect(db, folder, entries, manifest["budget_seconds"], max_new)
        if len(rows) < len(entries):
            return {"phase": phase, "paused": True, "measured": len(rows), "total": len(entries)}
        return _publish(folder, manifest, rows, training, locked)
