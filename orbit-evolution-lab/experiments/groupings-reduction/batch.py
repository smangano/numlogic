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
    if mode not in ("control", "start"):
        raise ValueError("bad mode")
    inputs = (ROOT/(mode+".json")).read_bytes()
    data = json.loads(inputs)
    code = 1494 if mode == "start" else 21566
    current = info()
    if current != json.loads((ROOT/"runtime.json").read_bytes()) or data["code"] != code:
        raise ValueError("unexpected runtime or scanner")
    if mode == "start" and current != json.loads((ROOT/"freeze.json").read_bytes())["runtime"]:
        raise ValueError("frozen runtime differs")
    out = ROOT/(mode+"-out")
    out.mkdir()
    start = time.monotonic()
    tasks = [(key, i) for key in sorted(data["starts"]) for i in range(24)]

    def one(task):
        key, i = task
        completed = subprocess.run(["unshare", "--user", "--map-root-user", "--net",
                                    sys.executable, "-IBS", "worker.py", mode, key, str(i)],
                                   cwd=ROOT, check=True, timeout=3600, stdout=subprocess.PIPE)
        raw = gzip.decompress(completed.stdout)
        row = json.loads(raw)
        if row["source"] != current["sha256"]["source.json"]:
            raise ValueError("source changed")
        name = f'{key}-{row["arm"]}-{row["seed"]}'
        with (out/(name+".json.gz")).open("xb") as f:
            f.write(completed.stdout)
        print(name, "complete", flush=True)
        return dict(name=name, sha256=sha256(raw).hexdigest(), cpu=row["cpu"],
                    attempts=row["attempts"], elapsed=row["elapsed"])

    with ThreadPoolExecutor(max_workers=len(tasks)) as pool:
        runs = list(pool.map(one, tasks))
    report = dict(runs=runs, code=code, inputs=sha256(inputs).hexdigest(),
                  elapsed=time.monotonic()-start, runtime=current)
    (out/"manifest.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")


if __name__ == "__main__":
    build() if sys.argv[1] == "build" else batch(sys.argv[1])
