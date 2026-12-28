"""Derive the notebook timeline from accepted histories. No proposals."""

import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def describe(ops):
    if not ops:
        return "No new reader selected"
    edits = []
    for source, bit, dest in ops:
        if bit == 2:
            edits.append(f"Merge state {source} into {dest}")
        else:
            edits.append(f"State {source} on bit {bit} goes to {dest}")
    return "  /  ".join(edits)


def timeline(root=HERE):
    summary = json.loads((root/"verified/summary.json").read_bytes())
    ref = summary["costs"]["reference"]
    walks = []
    for r in summary["runs"]:
        if r["arm"] != "walk" or r["start"] != "reference":
            continue
        log = json.loads(gzip.decompress((root/"locked"/(r["name"]+".json.gz")).read_bytes()))
        sizes, best, restarts, edits = [ref], [ref], [], []
        for i, step in enumerate(log["rounds"], 1):
            n = step["size"] if step["ops"] else sizes[-1]
            best.append(min(best[-1], n))
            label = describe(step["ops"])
            if step["restart"]:
                label += f". Restart at {best[-1]} states"
                n = best[-1]
                restarts.append(i)
            sizes.append(n)
            edits.append(label)
        if best[-1] != r["states"]:
            raise ValueError("best reader inconsistent with timeline")
        walks.append(dict(seed=r["seed"], sizes=sizes, best=best, restarts=restarts, edits=edits))
    return dict(code=summary["code"], reference=ref, target=27, walks=walks)


if __name__ == "__main__":
    print(json.dumps(timeline(), sort_keys=True, separators=(",", ":")))
