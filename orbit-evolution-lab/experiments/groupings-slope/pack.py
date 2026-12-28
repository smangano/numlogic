"""Export the same generic modules as the pilot. No prior runs or target data."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"groupings-1494"))
from pilot import export, encode


def bundle(dest):
    dest.mkdir()
    for name in ("worker.py","wide.cc","batch.py"):
        shutil.copyfile(HERE/name, dest/name)
    for name in ("normalize.inc","score.inc"):
        shutil.copyfile(HERE.parent/"groupings-expanded"/name, dest/name)
    modules = export()+[("slope",(HERE/"slope.py").read_text())]
    (dest/"source.json").write_bytes(encode(modules))


if __name__ == "__main__":
    bundle(Path(sys.argv[1]))
