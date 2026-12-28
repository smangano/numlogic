"""Prepare clean search bundles and authenticate the ledgers before evaluation."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import shutil
import sys

# Local batch, then shared implementations. Never export the evaluator.
from batch import CPP, FILES
from matched import ATTEMPTS, RUNS, encode

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "groupings-expanded"
sys.path.insert(0, str(HERE.parent / "groupings-1494"))
from pilot import export


def bundle(dest):
    dest.mkdir()
    for name in CPP:
        shutil.copyfile(ENGINE / name, dest / name)
    shutil.copyfile(HERE / "batch.py", dest / "batch.py")
    worker = (ENGINE / "worker.py").read_text()
    if worker.count("from expanded import ") != 1:
        raise ValueError("unexpected worker interface")
    (dest / "worker.py").write_text(worker.replace("from expanded import ", "from matched import "))
    modules = export() + [("expanded", (ENGINE / "expanded.py").read_text()),
                          ("matched", (HERE / "matched.py").read_text())]
    (dest / "source.json").write_bytes(encode(modules))


def freeze(first, second):
    current = json.loads((first / "runtime.json").read_bytes())
    if current != json.loads((second / "runtime.json").read_bytes()):
        raise ValueError("independent builds differ")
    for directory in (first, second):
        for name in FILES:
            if sha256((directory/name).read_bytes()).hexdigest() != current["sha256"][name]:
                raise ValueError("export changed")
    hashes = {p: sha256((HERE/p).read_bytes()).hexdigest() for p in
              ("DESIGN.md", "direct.py", "matched.py", "batch.py", "pack.py",
               "evaluate.py", "audit.py")}
    with (HERE/"freeze.json").open("x") as f:
        json.dump(dict(code=1494, runs=RUNS, attempts=ATTEMPTS, runtime=current,
                       files=hashes), f, indent=2, sort_keys=True)
        f.write("\n")


def read(directory, entry):
    data = gzip.decompress((directory/(entry["name"]+".json.gz")).read_bytes())
    if sha256(data).hexdigest() != entry["sha256"]:
        raise ValueError("run changed")
    return json.loads(data)


def lock(first, second):
    frozen = json.loads((HERE/"freeze.json").read_bytes())
    for name, expected in frozen["files"].items():
        if sha256((HERE/name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"changed input {name}")
    manifest, prefix = (json.loads((p/"manifest.json").read_bytes()) for p in (first, second))
    for m, n in ((manifest, ATTEMPTS), (prefix, 32)):
        if not (m["code"] == 1494 and m["budget"] == n and
                m["runtime"] == frozen["runtime"] and len(m["runs"]) == len(RUNS)):
            raise ValueError("manifest mismatch")
    draws, hashes = {}, {}
    for (arm, seed), entry, check in zip(RUNS, manifest["runs"], prefix["runs"]):
        row, copy = read(first, entry), read(second, check)
        name = f"{arm}-{seed}"
        if (entry["name"] != name or check["name"] != name or
                row["log"][:32] != copy["log"] or row["winners"] != entry["winners"] or
                len(row["log"]) != ATTEMPTS or row["stop"] != "attempts" or
                row["source"] != frozen["runtime"]["sha256"]["source.json"]):
            raise ValueError("independent export prefix or ledger mismatch")
        hashes[name] = sha256(encode(copy["log"])).hexdigest()
        fresh = {i:r[2] for i,r in enumerate(row["log"],1) if r[0] == "fresh"}
        if sorted(fresh) != [*range(2,17), *range(24,ATTEMPTS+1,8)]:
            raise ValueError("unexpected fresh schedule")
        if draws.setdefault(seed, fresh) != fresh:
            raise ValueError("paired fresh draws diverged")
    with (first/"prefixes.json").open("x") as f:
        json.dump(dict(hashes=hashes, cpu=sum(x["cpu"] for x in prefix["runs"])),
                  f, indent=2, sort_keys=True)
        f.write("\n")
    print("All 32 run hashes, paired draws and independent prefixes checked.")


if __name__ == "__main__":
    {"bundle":bundle, "freeze":freeze, "lock":lock}[sys.argv[1]](*map(Path,sys.argv[2:]))
