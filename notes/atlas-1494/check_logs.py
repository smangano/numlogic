"""Check logged retrieval lengths against a clean archive. No model calls.

    python3 -B notes/atlas-1494/check_logs.py /path/to/extracted/40e86cf
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
import atlas_index
import atlas_reader


def check(source, supplement):
    paths = {p.relative_to(source).as_posix(): p for p in sorted(source.rglob("*"))
             if p.is_file() and not p.is_symlink()}
    for logfile in sorted((HERE / "readers").glob("*.jsonl")):
        indexed = logfile.stem in {"r2", "r3"}
        available = paths | ({"INDEX.txt": supplement} if indexed else {})
        ops = Counter()
        opened = set()
        left = atlas_reader.TOTAL
        for n, line in enumerate(logfile.read_text().splitlines(), 1):
            req = argparse.Namespace(**json.loads(line))
            limit = min(atlas_reader.PER_READ, max(req.n, 1), left)
            chunk = ""
            for value in atlas_reader.lines(available, req):
                chunk += value + "\n"
                if len(chunk) >= limit:
                    break
            actual = len((chunk or "(no hits)")[:limit])
            if (n > atlas_reader.MAX_OPS or left <= 0 or actual != req.chars):
                raise ValueError(f"{logfile.name}:{n} expected {req.chars}, got {actual}")
            left -= actual
            ops[req.op] += 1
            if req.op == "read":
                opened.add(req.value)
        if ("INDEX.txt" in opened) != indexed:
            raise ValueError(f"Unexpected index access for {logfile.stem}")
        print(logfile.stem, sum(ops.values()), "ops", atlas_reader.TOTAL - left,
              "chars", len(opened), "files", dict(ops))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    source = parser.parse_args().source
    with TemporaryDirectory() as tmp:
        supplement = Path(tmp) / "INDEX.txt"
        supplement.write_text("\n".join(atlas_index.generate(source, 1494)) + "\n")
        digest = hashlib.sha256(supplement.read_bytes()).hexdigest()
        if digest != "8c91613792b1ef95efdc17c7c1fc5f60c4edb9b932297213fb68a135f94a7e50":
            raise ValueError(f"Index differs from the pilot. Check the snapshot. SHA256 {digest}")
        if [s.rstrip() for s in supplement.read_text().splitlines()] != (
                HERE / "INDEX.txt").read_text().splitlines():
            raise ValueError("Index preview differs")
        print("Index SHA256", digest)
        check(source, supplement)
