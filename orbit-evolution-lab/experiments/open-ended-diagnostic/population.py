"""Custodian-only metadata selection. Never import this from the explorer."""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "orbit-lab"))
from orbitlab import proof_data, scan

sys.path.insert(0, str(ROOT / "orbit-evolution-lab"))
from oel import scanner


def ordered(values, tag):
    def key(value):
        return hashlib.sha256(f"D1/{tag}/{value}".encode()).digest(), value
    return sorted(values, key=key)


def sample():
    dev = {r["code"]: r["family"] for r in proof_data.population()
           if r["split"] == "development"}
    controls = json.loads((ROOT / "orbit-evolution-lab/protocol/calibration.json").read_text())["controls"]
    assert controls == [26, 198, 5817, 39627]
    excluded = {dev[c] for c in controls}
    selected = ordered(set(dev.values()) - excluded, "family")[:4]
    codes = ordered((c for c in dev if dev[c] in selected), "table")
    rows = [scan.transitions(c) for c in codes]
    assert len(set(selected)) == 4 and not excluded.intersection(selected)
    for r in rows:
        scanner.table(r)
    return rows, [{"family": dev[c], "code": c} for c in codes]


if __name__ == "__main__":
    tables, identities = sample()
    private, public = map(Path, sys.argv[1:])
    for directory, name, data in [(private, "key", identities), (public, "tables", tables)]:
        with (directory / (name + ".json")).open("x") as handle:
            print(json.dumps(data, separators=(",", ":")), file=handle)
    print(len(tables), "anonymous tables from four complete groups")
