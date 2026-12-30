"""Reconstruct the D2.14 proof from scratch. Never run files from the archive."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


_GENERATOR = Path(__file__).with_name("d214search.py")
_FORMAT = "oel.d214.rediscovery.v1"


def generate():
    # Clean import path and no example inputs. This isolates data flow, not
    # untrusted code. The generator itself is part of the audited program.
    with TemporaryDirectory(prefix="oel-schema-") as tmp:
        source = _GENERATOR.read_bytes()
        Path(tmp, "search.py").write_bytes(source)
        try:
            result = subprocess.run(
                [sys.executable, "-I", "-S", "-B", "search.py"],
                cwd=tmp, stdin=subprocess.DEVNULL, capture_output=True,
                encoding="utf-8", timeout=30, check=True)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            raise RuntimeError(f"schema generation failed: {exc.stderr}") from exc
    return json.loads(result.stdout)


def build():
    proposed = generate()
    from . import d214apply
    source = proposed["source"]
    # apply checks the new theorem in a minimal Lean environment before
    # loading any scanner semantics, local certificates or M14 examples.
    results = d214apply.apply(source)
    cases = results.pop("cases")
    files = {"D214Schema.lean": source, **results}
    report = dict(format=_FORMAT, search=proposed["search"], cases=cases,
                  sha256={k: sha256(v.encode()).hexdigest() for k, v in files.items()})
    files["report.json"] = json.dumps(report, indent=2, sort_keys=True) + "\n"
    return files


def run(*, write=None, check=None):
    if write is not None and check is not None:
        raise ValueError("choose either write or check")
    files = build()
    if write is not None:
        write.mkdir(parents=True, exist_ok=False)
        for name, text in files.items():
            (write / name).write_bytes(text.encode())
    if check is not None:
        if {p.name for p in check.iterdir()} != set(files):
            raise ValueError("unexpected D2.14 file list")
        for name, text in files.items():
            path = check / name
            if path.is_symlink() or not path.is_file() or path.read_bytes() != text.encode():
                raise ValueError(f"D2.14 replay differs in {name}")
    report = json.loads(files["report.json"])
    return dict(chosen=report["search"]["chosen"], steps=len(report["search"]["steps"]),
                kernel_checked=["D214.recovered"] + [
                    f"D214.C{c['code']}.cycles" for c in report["cases"]])
