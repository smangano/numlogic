"""Run a frozen bundle on a Linux host. No repository checkout is required."""

from concurrent.futures import ThreadPoolExecutor
import gzip
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
CPP = ["fast.cc", "normalize.inc", "product.inc", "score.inc"]
FILES = [*CPP, "source.json", "worker.py", "batch.py"]


def tool(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def info():
    return dict(sha256={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in [*FILES, "fast.so"]},
                python=sys.version, compiler=tool("g++", "--version").splitlines()[0],
                arch=platform.machine(), isolation=tool("unshare", "--version"))


def build():
    (ROOT / "empty").mkdir(exist_ok=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "-fPIC", "-shared", "fast.cc", "-o", "fast.so"],
                   cwd=ROOT, check=True)
    (ROOT/"runtime.json").write_text(json.dumps(info(), indent=2, sort_keys=True)+"\n")


def batch(mode):
    target = mode in ("prefix", "launch")
    code = 1494 if target else 21566
    count = {"control":96,"prefix":32,"launch":20_000}[mode]
    current = info()
    if current != json.loads((ROOT/"runtime.json").read_text()):
        raise ValueError("unexpected environment")
    if target and current != json.loads((ROOT/"freeze.json").read_text())["runtime"]:
        raise ValueError("freeze mismatch")
    out = ROOT / mode
    out.mkdir()
    start = time.monotonic()
    names = ["directed-0", "uniform-0"] + [
        f"{arm}-{s}" for s in range(8) for arm in ("random","neutral","evolution","structure")]

    def one(i):
        name = names[i]
        final = out / (name + ".json.gz")
        part = out / (name + ".partial")
        with part.open("xb") as f:
            subprocess.run(["unshare", "--user", "--map-root-user", "--net", sys.executable,
                            "-IBS", "worker.py", str(i), str(count), str(code)],
                           stdout=f, cwd=ROOT, check=True, timeout=3600)
        data = gzip.decompress(part.read_bytes())
        row = json.loads(data)
        if (row["code"] != code or row["arm"]+"-"+str(row["seed"]) != name or
                row["budget"] != count or row["source"] != current["sha256"]["source.json"] or
                row["fixed"] != (5 if target else 3)):
            raise ValueError("worker mismatch")
        if len(row["log"]) != count and not (i == 0 and row["stop"] == "exhausted" or
                                             i == 1 and row["stop"].startswith("uniform-")):
            raise ValueError("incomplete worker")
        part.rename(final)
        print(name, "complete", flush=True)
        return dict(name=name, sha256=sha256(data).hexdigest(), cpu=row["cpu"],
                    elapsed=row["elapsed"], attempts=len(row["log"]), stop=row["stop"],
                    winners=row["winners"])

    with ThreadPoolExecutor(34) as pool:
        runs = list(pool.map(one, range(len(names))))
    report = dict(runs=runs, code=code, budget=count, elapsed=time.monotonic()-start,
                  runtime=current)
    (out/"manifest.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")


if __name__ == "__main__":
    build() if sys.argv[1] == "build" else batch(sys.argv[1])
