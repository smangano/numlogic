"""Generate standalone bundles from generic code, and both starts from scratch."""

from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

import beam
from direct import Construction, FLAT
import search
from search import CODE, WORD, encode, fingerprint

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "groupings-expanded"
sys.path.insert(0, str(HERE.parent / "groupings-1494"))
from pilot import export


def build(code, word):
    splits, winners = beam.solve(code, word)
    ref = Construction(code, word)
    base = ref.offer(FLAT, "move")
    target = ref.backward(base)
    if target.paths:
        raise ValueError("reference allows target")
    starts = {"reference": asdict(target.graph.joint)}
    if winners and winners[0].graph.joint != target.graph.joint:
        starts["beam"] = asdict(winners[0].graph.joint)
    return dict(code=code, word=word, starts=starts, reference=ref.log, splits=splits,
                beam_winners=[w.attempt for w in winners])


def bundle(dest):
    dest.mkdir()
    for name in ("fast.cc", "normalize.inc", "product.inc", "score.inc"):
        shutil.copyfile(ENGINE/name, dest/name)
    for name in ("batch.py", "worker.py"):
        shutil.copyfile(HERE/name, dest/name)
    modules = export() + [("expanded", (ENGINE/"expanded.py").read_text()),
                         ("search", (HERE/"search.py").read_text())]
    (dest/"source.json").write_bytes(encode(modules))


def freeze(first, second):
    runtime = json.loads((first/"runtime.json").read_bytes())
    if runtime != json.loads((second/"runtime.json").read_bytes()):
        raise ValueError("independent builds differ")
    for d in (first, second):
        for file, h in runtime["sha256"].items():
            if file != "fast.so" and sha256((d/file).read_bytes()).hexdigest() != h:
                raise ValueError("bundle changed")
    files = ("DESIGN.md", "prepare.py", "search.py", "beam.py", "batch.py", "worker.py",
             "replay.py", "../groupings-matched/direct.py")
    return dict(code=CODE, word=WORD, jobs=search.JOBS, runtime=runtime,
                files={p:sha256((HERE/p).read_bytes()).hexdigest() for p in files})


def save(path, obj):
    with path.open("x") as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    mode, *args = sys.argv[1:]
    if mode == "bundle":
        bundle(Path(args[0]))
    elif mode == "control":
        save(Path(args[0]), build(21566, (1,)*6))
    elif mode == "freeze":
        save(HERE/"freeze.json", freeze(*map(Path, args)))
    elif mode == "start":
        for name, h in json.loads((HERE/"freeze.json").read_bytes())["files"].items():
            if sha256((HERE/name).read_bytes()).hexdigest() != h:
                raise ValueError(f"frozen file changed: {name}")
        save(HERE/"start.json", build(CODE, WORD))
    else:
        raise ValueError("expected bundle, control, freeze or start")
