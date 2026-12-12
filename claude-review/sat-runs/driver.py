"""Run a batch of prover jobs with a wall-clock limit each, killing the whole process group on timeout.

usage: driver.py <parallelism> <limit_seconds> <jobs.tsv>
jobs.tsv: one job per line:  name <TAB> prover arguments (rule file path first)
Writes <name>.log next to this script and prints one summary line per job.
"""
import os, signal, subprocess, sys, time

REPO = "/home/coder/ext/yah/repo"
PY = REPO + "/.venv/bin/python"
OUT = os.path.dirname(os.path.abspath(__file__))
MEANING = {19: "QED", 29: "UNSAT", 11: "PARTIAL", 0: "none"}

def summarize(name, rc, secs):
    log = open(f"{OUT}/{name}.log", errors="replace").read()
    removed = []
    lines = log.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("Relatively"):
            j = i + 1
            while j < len(lines) and lines[j].startswith("  "):
                removed.append(lines[j].strip()); j += 1
    cnf = [l for l in lines if l.startswith("CNF:")]
    status = "TIMEOUT" if rc == -9 else MEANING.get(rc, f"rc={rc}")
    print(f"{name:42s} {status:8s} {secs:7.1f}s  {cnf[0].split('(')[0].strip() if cnf else ''}"
          + (f"  removed: {'; '.join(removed)}" if removed else ""), flush=True)

def main():
    par, limit, jobfile = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
    jobs = [l.rstrip("\n").split("\t") for l in open(jobfile) if l.strip() and not l.startswith("#")]
    running = []
    while jobs or running:
        while jobs and len(running) < par:
            name, args = jobs.pop(0)
            f = open(f"{OUT}/{name}.log", "w")
            p = subprocess.Popen([PY, "-u", "prover/main.py"] + args.split() + ["--printascii"],
                                 cwd=REPO, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
            running.append((name, p, time.time(), f))
        time.sleep(0.2)
        for item in list(running):
            name, p, t0, f = item
            rc = p.poll()
            if rc is None and time.time() - t0 > limit:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                p.wait(); rc = -9
            if rc is not None:
                # make sure no solver children are left behind
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                f.close(); running.remove(item)
                summarize(name, rc, time.time() - t0)

main()
