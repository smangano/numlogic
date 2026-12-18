"""rebuild.py - independent rebuild of the switch-construction Lean proofs.

Does not use any of the audit_*.py scripts.  It reads the import lines of the target modules, takes the transitive
closure inside this repository, compiles every module from source with the pinned Lean (lean-toolchain) into a fresh
directory, greps the sources for sorry / axiom / native_decide / unsafe / implemented_by, and prints the axioms
each named theorem depends on.

  python3 -B rebuild.py LEAN_BIN_DIR OUT_DIR [JOBS]
"""
import os, re, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
TARGETS = {
    "SmallMachinePairCarry": [],
    "SmallMachineZero": ["positive_suffices", "via_detour", "positive_loop", "connected_suffices"],
    "SmallMachineReturns": [],
    "SmallMachineClosed": [],
    "SmallMachineRepay": ["split"],
    "SmallMachineLoopCover": ["nine"],
    "SmallMachineIsolated": [],
    "SmallMachineOriginal": ["first"],
    "SmallMachineHome": ["all_iff", "injective"],
    "SmallMachineSharedSeries": ["profitable", "blocks", "bridges"],
    "SmallMachineThin": ["all_iff"],
    "SmallMachineDelayed": ["update"],
    "SmallMachineTrap": ["sharp"],
    "SmallMachineSingleTime": [],
    "SmallMachineReturnWord": [],
}

def imports(mod):
    out = []
    for line in (LEAN / (mod + ".lean")).read_text().splitlines():
        m = re.match(r"\s*import\s+(\S+)", line)
        if m and (LEAN / (m.group(1) + ".lean")).exists(): out.append(m.group(1))
    return out

def closure(targets):
    deps = {}; stack = list(targets)
    while stack:
        m = stack.pop()
        if m in deps: continue
        deps[m] = imports(m); stack += deps[m]
    return deps

def main():
    lean = str(Path(sys.argv[1]) / "lean"); out = Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    targets = [t for t in TARGETS if (LEAN / (t + ".lean")).exists()]
    missing = [t for t in TARGETS if t not in targets]
    deps = closure(targets); env = dict(os.environ, LEAN_PATH=str(out))
    print("modules in the closure:", len(deps), " lines:", sum(len((LEAN / (m + ".lean")).read_text().splitlines()) for m in deps), " missing targets:", missing, flush=True)
    bad = {}
    for m in deps:
        src = (LEAN / (m + ".lean")).read_text()
        src = re.sub(r"/-.*?-/", "", src, flags=re.S); src = re.sub(r"--.*", "", src)
        hits = [w for w in ("sorry", "native_decide", "unsafe", "implemented_by", "extern") if re.search(r"\b" + w + r"\b", src)]
        if re.search(r"^\s*axiom\b", src, flags=re.M): hits.append("axiom")
        if hits: bad[m] = hits
    print("source scan (sorry, axiom, native_decide, unsafe, implemented_by, extern):", bad or "none found", flush=True)
    done = set(); failed = {}; times = {}
    def compile(m):
        t = time.time()
        r = subprocess.run([lean, "-o", str(out / (m + ".olean")), m + ".lean"], cwd=LEAN, env=env, capture_output=True, text=True)
        times[m] = time.time() - t
        return m, r.returncode, (r.stdout + r.stderr).strip()
    remaining = set(deps)
    with ThreadPoolExecutor(jobs) as ex:
        while remaining:
            ready = [m for m in remaining if all(d in done for d in deps[m])]
            if not ready: break
            for m, rc, msg in ex.map(compile, ready):
                remaining.discard(m)
                if rc == 0:
                    done.add(m)
                    if msg: print("  messages from", m, ":", msg[:300].replace("\n", " | "), flush=True)
                else: failed[m] = msg[:600]
            print("built %d of %d" % (len(done), len(deps)), flush=True)
    print("compiled:", len(done), "failed:", failed, "blocked:", sorted(remaining))
    print("slowest:", sorted(((round(v), k) for k, v in times.items()), reverse=True)[:6])
    names = [(m, t) for m in targets if m in done for t in TARGETS[m]]
    q = "".join("import %s\n" % m for m in sorted({m for m, _ in names})) + "".join("#print axioms %s.%s\n" % n for n in names)
    r = subprocess.run([lean, "--stdin"], input=q, cwd=ROOT, env=env, capture_output=True, text=True)
    print(r.stdout + r.stderr)

if __name__ == "__main__": main()
