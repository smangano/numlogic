"""Cross-check LatticeLongSearch.c against the Python rules it implements.

Builds the C program, then
1. requires the known reduced-orbit counts at eight short periods, for
   several leaf sizes and thread counts;
2. compares the number of surviving prefixes at every depth with a
   breadth-first walk that calls `advance` from LatticeLongPilot.py
   (complete tree at (19, 12); depths up to --depth at (103, 65) and
   (84, 53));
3. stops a capped run and resumes it, requiring the same totals as an
   uninterrupted run.

Run from the repository root: python3 -B experiments/LatticeLongSearchCheck.py
"""
import argparse
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from LatticeLongPilot import advance, start  # noqa: E402

SOURCE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "LatticeLongSearch.c")

# Reduced orbits by number of distinct nonzero entries, from size one.
# Sources: notes/lattice-2465.md (Lean counts) and the board, 2026-12-18.
KNOWN = {
    (1, 1): [1], (3, 2): [1, 3, 1], (11, 7): [1, 1], (19, 12): [0, 15, 13, 4, 1],
    (2, 1): [1], (5, 3): [0, 1], (8, 5): [0, 5, 11, 6, 1], (46, 29): [0, 1],
}


def run(exe, q, a, tmp, *extra, name="t", fresh=True, ok=(0,)):
    prefix = os.path.join(tmp, name)
    if fresh and os.path.exists(prefix + ".ckpt"):
        os.remove(prefix + ".ckpt")
    proc = subprocess.run([exe, "-q", str(q), "-a", str(a), "-o", prefix, *map(str, extra)],
                          capture_output=True, text=True)
    if proc.returncode not in ok:
        raise RuntimeError((q, a, extra, proc.returncode, proc.stderr[-500:]))
    out = {"sizes": [], "complete": "status: COMPLETE" in proc.stdout}
    for line in proc.stdout.splitlines():
        if line.startswith("nodes by depth:"):
            out["hist"] = list(map(int, line.split(":")[1].split()))
        elif line.startswith("nodes="):
            out["nodes"] = int(line.split()[0].split("=")[1])
        elif line.startswith("  size "):
            out["sizes"].append(int(line.split(":")[1]))
    out["cycles"] = proc.stdout.split("canonical representatives", 1)[1].splitlines()[1:]
    return out


def python_hist(q, a, depth, leaf=6):
    """Surviving prefixes by depth under Codex's `advance`."""
    level = [(start(q, a), 0)]
    # The C program starts from odd maxima only; drop the even top row.
    while level[0][0][-1][0] % 2 == 0:
        level[0][0].pop()
    hist = [1]
    for t in range(min(depth, q)):
        nxt = []
        for rows, b in level:
            if len(rows) <= leaf:
                continue
            for active in (True, False):
                child = advance(q, a, t, b, rows, active)
                if child:
                    nxt.append((child, b + int(active)))
        hist.append(len(nxt))
        level = nxt
    return hist


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=16)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "LatticeLongSearch")
        subprocess.run([args.cc, "-O2", "-pthread", "-o", exe, SOURCE, "-lm"], check=True)

        for (q, a), want in KNOWN.items():
            base = None
            for leaf in (0, 1, 3, 6):
                for jobs in (1, 4):
                    got = run(exe, q, a, tmp, "--leaf", leaf, "-j", jobs, "--budget", 256)
                    if not got["complete"] or got["sizes"] != want:
                        raise AssertionError((q, a, leaf, jobs, got["sizes"], want))
                    base = base or got["cycles"]
                    if got["cycles"] != base:
                        raise AssertionError((q, a, leaf, jobs, "different cycles"))
            print(f"q={q} a={a}: sizes {want} for leaf 0, 1, 3, 6 and 1 or 4 threads")

        got = run(exe, 19, 12, tmp)
        want = python_hist(19, 12, 19)
        if got["hist"] != want:
            raise AssertionError(("depth profile", 19, got["hist"], want))
        print(f"q=19 a=12: complete tree, {sum(want)} prefixes, agrees with the Python rules at every depth")

        for q, a in ((103, 65), (84, 53)):
            got = run(exe, q, a, tmp, "--max-depth", args.depth, ok=(0, 4))
            want = python_hist(q, a, args.depth)
            if got["hist"][:args.depth + 1] != want:
                raise AssertionError(("depth profile", q, got["hist"][:args.depth + 1], want))
            print(f"q={q} a={a}: prefixes by depth 0..{args.depth} agree: {want}")

        # Interrupt by node cap, resume twice, compare with one uninterrupted run.
        whole = run(exe, 46, 29, tmp, "-j", 2, name="whole")
        part = run(exe, 46, 29, tmp, "-j", 3, "--max-nodes", 4000, "--budget", 512, name="part", ok=(4,))
        if part["complete"]:
            raise AssertionError("cap did not stop the run")
        run(exe, 46, 29, tmp, "-j", 3, "--max-nodes", 15000, "--budget", 512, name="part", fresh=False, ok=(4,))
        done = run(exe, 46, 29, tmp, "-j", 4, name="part", fresh=False)
        for key in ("complete", "nodes", "hist", "sizes", "cycles"):
            if done[key] != whole[key]:
                raise AssertionError(("resume", key, done[key], whole[key]))
        print(f"q=46 a=29: capped at {part['nodes']} nodes, resumed twice, same {whole['nodes']} nodes and cycles")
    print("All checks passed.")


if __name__ == "__main__":
    main()
