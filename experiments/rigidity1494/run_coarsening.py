"""Reproduce the bounded all-cut pilot. Requires Python 3.10+ and a C++17 compiler."""

import argparse
import csv
import itertools
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

from verify_coarsening import check_record, self_test, verify

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parents[1] / "results" / "rigidity1494" / "coarsened"
SEEDS = (42, 442, 8442)


def report(line):
    label, rows, peak, *widths = line.split()
    profile = list(map(int, widths))
    if max(profile) != int(peak):
        raise ValueError(line)
    return label, (int(rows), profile)


def write_csv(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def sweep(out, work, deadline):
    def run(args):
        return subprocess.check_output(
            args, text=True, timeout=max(0, deadline - time.monotonic())
        ).splitlines()

    for stem in ("coarsen", "check_profiles"):
        run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                HERE / (stem + ".cpp"),
                "-o",
                work / stem,
            ]
        )
    # An independent baseline enumerates the orbits and groups exact suffixes.
    exact = {}
    for line in run([work / "check_profiles", "--pilot"]):
        title, widths = line.split(":")
        exact[int(title.split()[1])] = (int(title.split()[3]), list(map(int, widths.split())))
    records, cuts = [], []
    temp = work / "certificate.json"
    for n in range(14, 21):
        trials = []
        base_rows, base = exact[n]
        path = out / f"subset-{n}.json"
        run([work / "coarsen", str(n), "subset", path])
        subset = verify(json.loads(path.read_text()))
        check_record(subset)
        if subset["n"] != n or any(a > b for a, b in zip(subset["widths"], base, strict=True)):
            raise ValueError("the subset control increased a layer")
        projections = {}
        configs = list(itertools.product(("exact", "project"), ("single", "both"), SEEDS))
        # In the first 84 runs these were the two widths within two
        # states of saving another bit. Keep the follow-up distinct.
        if n in (15, 18):
            configs.extend(itertools.product(("exact", "project"), ("both",), range(16)))
        for index, (start, policy, seed) in enumerate(configs):
            log = run([work / "coarsen", str(n), start, policy, str(seed), temp])
            entries = [report(line) for line in log]
            if entries[0] != ("baseline", exact[n]):
                raise ValueError("symbolic and enumerated baselines disagree")
            for label, data in entries:
                if label.startswith("cut"):
                    k = int(label[3:])
                    if projections.setdefault(k, data) != data:
                        raise ValueError("inconsistent projection")
            init = next(j for j, (label, _) in enumerate(entries) if label == "initial")
            info = verify(json.loads(temp.read_text()))
            widths = info["widths"]
            if info["n"] != n or entries[-1] != ("final", (info["admitted"], widths)):
                raise ValueError("certificate disagrees with search")
            rec = dict(
                n=n,
                stage="main" if index < 12 else "followup",
                start=start,
                policy=policy,
                seed=seed,
                baseline=max(base),
                height=info["height"],
                initial=max(entries[init][1][1]),
                peak=info["peak"],
                bits=info["bits"],
                admitted=info["admitted"],
                cuts=" ".join(map(str, info["peak_cuts"])),
                steps=" ".join(label for label, _ in entries[init + 1 : -1]),
            )
            score = (info["peak"], sum(v * v for v in widths))
            trials.append((score, rec, widths, temp.read_bytes()))
        _, best, widths, cert = min(trials, key=lambda t: t[0])
        for _, rec, _, _ in trials:
            records.append(dict(rec, saved=int(rec is best)))
        check_record(best)
        (out / f"n{n}.json").write_bytes(cert)
        projected = min(
            projections,
            key=lambda k: (max(projections[k][1]), sum(v * v for v in projections[k][1])),
        )
        projected_rows, intermediate = projections[projected]
        for k, (a, b, d) in enumerate(zip(base, intermediate, widths, strict=True)):
            cuts.append(
                dict(
                    n=n,
                    cut=k,
                    exact=a,
                    subset=subset["widths"][k],
                    projected=b,
                    final=d,
                    projection_cut=projected,
                    reached=base_rows,
                    subset_rows=subset["admitted"],
                    projection_rows=projected_rows,
                    admitted=best["admitted"],
                )
            )
        print(n, max(base), subset["peak"], max(intermediate), best, flush=True)
    write_csv(out / "trials.csv", records)
    write_csv(out / "cuts.csv", cuts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT)
    parser.add_argument("--seconds", type=int, default=1800)
    args = parser.parse_args()
    deadline = time.monotonic() + args.seconds
    self_test()
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        out = work / "out"
        out.mkdir()
        sweep(out, work, deadline)
        args.output.mkdir(parents=True, exist_ok=True)
        for f in out.iterdir():
            (args.output / f.name).write_bytes(f.read_bytes())


if __name__ == "__main__":
    main()
