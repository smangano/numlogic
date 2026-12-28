"""Run only the exported code in isolated Linux namespaces."""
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


def runtime():
    files = ("source.json","worker.py","batch.py","wide.cc","normalize.inc","score.inc","fast.so")
    return dict(compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
                arch=platform.machine(), python=sys.version,
                hashes={k:sha256((ROOT/k).read_bytes()).hexdigest() for k in files})


def build():
    (ROOT/"empty").mkdir(exist_ok=True)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared","wide.cc","-o","fast.so"],
                   cwd=ROOT,check=True)
    (ROOT/"runtime.json").write_text(json.dumps(runtime(),indent=2,sort_keys=True)+"\n")


def run(mode):
    stamp = runtime()
    if stamp != json.loads((ROOT/"runtime.json").read_text()):
        raise ValueError("runtime changed")
    if mode=="target" and stamp != json.loads((ROOT/"freeze.json").read_text()):
        raise ValueError("target needs frozen runtime")
    directory = ROOT/mode
    directory.mkdir()

    def one(policy):
        start = time.monotonic()
        path = directory/(policy+".json.gz")
        with path.open("xb") as f:
            subprocess.run(["unshare","--user","--map-root-user","--net",sys.executable,
                            "-IBS","worker.py",policy,mode],cwd=ROOT,check=True,stdout=f,
                           timeout=750)
        data = gzip.decompress(path.read_bytes())
        record = json.loads(data)
        if (record["source"] != stamp["hashes"]["source.json"] or record["policy"] != policy
                or record["code"] != (21566 if mode=="control" else 1494)):
            raise ValueError("wrong run")
        print(policy,"locked",flush=True)
        return dict(policy=policy,sha256=sha256(data).hexdigest(),elapsed=time.monotonic()-start)

    with ThreadPoolExecutor(max_workers=3) as pool:
        runs = list(pool.map(one, ("cycle","beam","wide")))
    (directory/"manifest.json").write_text(json.dumps(dict(runtime=stamp,runs=runs),
                                                     indent=2,sort_keys=True)+"\n")


if __name__=="__main__":
    mode = sys.argv[1]
    if mode == "build":
        build()
    elif mode in ("control","target"):
        run(mode)
    else:
        raise ValueError(mode)
