"""Combine the verified theorem sources in a fresh Lake project for one source build."""
import argparse
import json
import shutil
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("baseline", type=Path, help="extracted v2.1 baseline, with pinned Lake dependencies")
parser.add_argument("companion", type=Path, help="output of the v1.1 supplement's assemble.py")
parser.add_argument("output", type=Path, help="new directory for the source build")
args = parser.parse_args()
baseline, companion, output = [p.resolve() for p in (args.baseline, args.companion, args.output)]


def sources(root):
    folders = ("Erdos1135", "FormalConjectures", "Verification")
    paths = list(root.glob("*.lean"))
    for folder in folders:
        paths.extend((root / folder).rglob("*.lean"))
    return {p.relative_to(root): p for p in paths}


def manifest(root):
    return json.loads((root / "lake-manifest.json").read_text())


left, right = sources(baseline), sources(companion)
shared = left.keys() & right.keys()
assert (len(left), len(right), len(shared)) == (389, 389, 377)
assert all(left[p].read_bytes() == right[p].read_bytes() for p in shared)
assert manifest(baseline)["packages"] == manifest(companion)["packages"]
assert (baseline / "lean-toolchain").read_bytes() == (companion / "lean-toolchain").read_bytes()
output.mkdir()
for relative, source in (left | right).items():
    destination = output / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
for name in ("lean-toolchain", "lake-manifest.json"):
    shutil.copyfile(baseline / name, output / name)
config = (baseline / "lakefile.toml").read_text()
(output / "lakefile.toml").write_text(config + '\n[[lean_lib]]\nname = "CollatzPredecessorDensity"\n')
(output / ".lake").mkdir()
(output / ".lake/packages").symlink_to(baseline / ".lake/packages", target_is_directory=True)
print(f"Copied {len(left | right)} Lean files including 4 verification modules. {len(shared)} shared sources are byte-identical.")
