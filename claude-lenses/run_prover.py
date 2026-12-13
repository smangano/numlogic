"""Run the Yolcu-Aaronson-Heule prover on a list of jobs with a time limit each.

usage: PROVER_REPO=/path/to/rewriting-collatz run_prover.py <parallel> <limit_s> <jobs.tsv> <logdir>
jobs.tsv: name <TAB> rule file (relative to this directory) and prover flags
Exit codes of the prover: 19 QED (all strict rules removed), 29 UNSAT (no
interpretation in the template), 11 PARTIAL (some strict rules removed).
"""
import os, signal, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.environ["PROVER_REPO"]
PY = os.environ.get("PROVER_PY", REPO + "/.venv/bin/python")
MEANING = {19: "QED", 29: "UNSAT", 11: "PARTIAL", 0: "none"}


def main():
    par, limit, jobfile, logdir = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4]
    os.makedirs(logdir, exist_ok=True)
    jobs = [l.rstrip("\n").split("\t") for l in open(jobfile) if l.strip() and not l.startswith("#")]
    running = []
    while jobs or running:
        while jobs and len(running) < par:
            name, args = jobs.pop(0)
            args = args.split()
            args[0] = os.path.join(HERE, args[0])
            f = open(f"{logdir}/{name}.log", "w")
            p = subprocess.Popen([PY, "-u", "prover/main.py"] + args + ["--printascii"],
                                 cwd=REPO, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
            running.append((name, p, time.time(), f))
        time.sleep(0.2)
        for item in list(running):
            name, p, t0, f = item
            rc = p.poll()
            if rc is None and time.time() - t0 > limit:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                rc = -9
            if rc is not None:
                f.close()
                running.remove(item)
                status = "TIMEOUT" if rc == -9 else MEANING.get(rc, f"rc={rc}")
                print(f"{name}\t{status}\t{time.time() - t0:.1f}", flush=True)


if __name__ == "__main__":
    main()
