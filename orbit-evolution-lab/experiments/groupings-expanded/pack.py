"""Create clean exports, pin the runtime and check sealed-run identities."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "groupings-1494"))
from pilot import export, encode
from batch import FILES
from expanded import ATTEMPTS, RUNS


def bundle(dest):
    dest.mkdir()
    for name in FILES:
        if name != "source.json":
            shutil.copyfile(HERE / name, dest / name)
    modules = export() + [("expanded", (HERE/"expanded.py").read_text())]
    (dest/"source.json").write_bytes(encode(modules))


def freeze(first, second):
    current = json.loads((first/"runtime.json").read_text())
    if current != json.loads((second/"runtime.json").read_text()):
        raise ValueError("independent builds differ")
    for directory in (first,second):
        for name in FILES:
            if sha256((directory/name).read_bytes()).hexdigest() != current["sha256"][name]:
                raise ValueError("export changed")
    hashes = {p:sha256((HERE/p).read_bytes()).hexdigest()
              for p in ("DESIGN.md", "expanded.py", "pack.py", "check.py", "stats.py")}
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
    frozen = json.loads((HERE/"freeze.json").read_text())
    manifest, prefix = (json.loads((p/"manifest.json").read_text()) for p in (first,second))
    for m,n in ((manifest,ATTEMPTS), (prefix,32)):
        if not (m["code"] == 1494 and m["budget"] == n and
                m["runtime"] == frozen["runtime"] and len(m["runs"]) == len(RUNS)):
            raise ValueError("manifest mismatch")
    draws, hashes = {}, {}
    for (arm, seed), entry, check in zip(RUNS,manifest["runs"],prefix["runs"]):
        row, copy = read(first, entry), read(second, check)
        name = f"{arm}-{seed}"
        if (entry["name"] != name or check["name"] != name or
                row["log"][:32] != copy["log"] or row["winners"] != entry["winners"]):
            raise ValueError("independent export prefix mismatch")
        hashes[name] = sha256(encode(copy["log"])).hexdigest()
        coupling = {i:r[2] for i,r in enumerate(row["log"],1) if r[0]=="fresh"
                    and (arm!="random" or i<=16)}
        if arm == "random":
            draws[seed] = coupling
        elif arm in ("neutral", "evolution", "structure"):
            if not all(coupling.get(i) == h for i,h in draws[seed].items()):
                raise ValueError("fresh draws diverged")
            draws[seed] = coupling
            if sorted(coupling) != [*range(2,17),*range(24,ATTEMPTS+1,8)]:
                raise ValueError("unexpected fresh schedule")
    (first/"prefixes.json").write_text(json.dumps(dict(hashes=hashes,
        cpu=sum(x["cpu"] for x in prefix["runs"])), indent=2, sort_keys=True)+"\n")
    print("All 34 run hashes, paired draws and independent prefixes checked.")


if __name__ == "__main__":
    {"bundle":bundle, "freeze":freeze, "lock":lock}[sys.argv[1]](*map(Path,sys.argv[2:]))
