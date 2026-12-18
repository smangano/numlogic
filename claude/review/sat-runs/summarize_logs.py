"""Build one table of every search from the job lists, the per-job logs and the driver's result lines.

usage: summarize_logs.py <sat-runs dir> [extra result files ...]  > results-all.tsv
Columns: job, rule file, prover flags, status, wall seconds (as recorded by driver.py), solver seconds
(from the log), note.
Status is read from the log and cross-checked against the driver's line when one was recorded.
PARTIAL means some rules were removed and the search then went on with the rest; the note says how it ended.
"""
import glob, os, re, sys
d = sys.argv[1]
recorded = {}
for path in sorted(glob.glob(f"{d}/results-*.txt")) + sys.argv[2:]:
    for line in open(path, errors="replace"):
        m = re.match(r"(\S+)\s+(QED|UNSAT|PARTIAL|TIMEOUT|none|rc=\S+)\s+([\d.]+)s", line)
        if m:
            recorded[m.group(1)] = (m.group(2), float(m.group(3)))

def from_log(name):
    try:
        log = open(f"{d}/{name}.log", errors="replace").read()
    except FileNotFoundError:
        return "NO LOG", "", []
    removed = []
    lines = log.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("Relatively"):
            j = i + 1
            while j < len(lines) and lines[j].startswith("  "):
                removed.append(lines[j].strip()); j += 1
    qed = any(l.strip() == "QED" for l in lines)
    unsat = [l for l in lines if l.startswith("UNSAT")]
    secs = re.findall(r"^(?:UNSAT \(|SAT \(Attempt \d+, )([\d.]+) s\)", log, re.M)
    if qed: status = "QED"
    elif unsat and removed: status = "PARTIAL"
    elif unsat: status = "UNSAT"
    elif removed: status = "PARTIAL"
    else: status = "TIMEOUT"
    return status, (secs[-1] if secs else ""), removed

print("job\trule file\tflags\tstatus\twall s\tsolver s\tnote")
bad = 0
for jf in sorted(glob.glob(f"{d}/jobs-*.tsv")):
    for line in open(jf):
        if not line.strip() or line.startswith("#"):
            continue
        name, args = line.rstrip("\n").split("\t")
        parts = args.split()
        rulefile, flags = os.path.basename(parts[0]), " ".join(parts[1:])
        status, solver, removed = from_log(name)
        note = []
        if name in recorded:
            rstat, wall = recorded[name]
            if rstat == "none": rstat = "TIMEOUT"
            if status == "PARTIAL":
                # the driver records how the run ended after the removals
                note.append("after the removals: " + rstat)
            elif rstat != status:
                bad += 1; note.append(f"driver recorded {rstat}")
            wall = f"{wall:.1f}"
        else:
            wall = ""
        if status == "TIMEOUT" and not wall:
            note.append("no result line in the log")
        if "-nw 3" in flags and "-rw 4" in flags and status == "QED":
            status = "INVALID"
            note.append("printed QED is not a proof: with -rw 4 -nw 3 no non-negative value is representable (board, 20:00 entry, section 3)")
        if removed and status in ("PARTIAL", "QED"):
            note.append("removed: " + "; ".join(removed))
        print("\t".join([name, rulefile, flags, status, wall or "-", solver or "-", " | ".join(note) or "-"]))
print(f"# {bad} disagreements between log status and driver status", file=sys.stderr)
