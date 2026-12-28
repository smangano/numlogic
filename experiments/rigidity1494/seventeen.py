"""Verify or regenerate the Lean certificates for the seventeen-state bound.

Run without -O, with Python 3.10+ and C++17 supporting unsigned __int128.
The list of blocks is only a source of hints. Lean checks both coverage
and every coloring obstruction, independently of replay17.py and Z3.
"""

import argparse
import ctypes
from dataclasses import replace
from functools import cache
from pathlib import Path
import subprocess
import tempfile

from blind15 import SIXTEEN, filter_table, generate_tables
from check_seventeen import edge_sets
import color15
from derive_cuts import certificates, size
import fifteen

INSTANCE = replace(SIXTEEN, name="Seventeen", gap=22, colors=15,
                   blind="Blind.D16M16", generator="seventeen")
BLOCKS = tuple(Path(__file__).with_name("blocks17.txt").read_text().splitlines())


def cover(table):
    """Speed up ordinary cliques on short prefixes using the C++ proof helper."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "cuts17.so"
        subprocess.run(["c++", "-std=c++17", "-O3", "-shared", "-fPIC",
                        Path(__file__).with_name("cuts17.cpp"), "-o", path], check=True)
        query = ctypes.CDLL(str(path)).cuts17
        query.argtypes = [ctypes.POINTER(ctypes.c_uint), ctypes.c_char_p, ctypes.c_int,
                          ctypes.POINTER(ctypes.c_int)]
        rows = filter_table(INSTANCE)
        assert all(0 <= x < len(rows) for row in rows for x in row)
        data = (ctypes.c_uint * (len(rows)*4))(*(x for row in rows for x in row))

        def clique(w, inst):
            if len(w) >= 127:
                return fifteen.clique(w, inst)
            result = (ctypes.c_int * 16)()
            return list(result) if query(data, w.encode(), len(w), result) else None

        return fifteen.search(INSTANCE, BLOCKS, table, clique_fn=clique)


@cache
def conflicts(w):
    return edge_sets(w)[1]


def block_module():
    # Name the words separately to bound the elaboration depth.
    names = [f"word{i}" for i in range(len(BLOCKS))]
    entries = "".join(f"private def {n} : List Tag := {fifteen.labels(w)}\n"
                      for n, w in zip(names, BLOCKS, strict=True))
    return f"""import {INSTANCE.module}Tree
{fifteen.header(INSTANCE)}
open SmallMachine1494Lift

{entries}
def blocks : List (List Tag) :=
  [{','.join(names)}]
{fifteen.end(INSTANCE)}"""


def generate(write):
    inst = INSTANCE
    table = generate_tables(inst, write)
    root = cover(table)
    for name, source in fifteen.modules(root, inst, BLOCKS, groups_count=24):
        if name == inst.module + "Blocks":
            source = block_module()
        fifteen.output(name, source, write)
    data = certificates(BLOCKS, target=16, edge_fn=conflicts)
    sizes = [size(proof) for _, proof in data]
    print(len(data), "blocks,", sum(sizes), "terminal contradictions, largest", max(sizes))
    color15.statistics(data)
    for name, source in color15.modules(data, None, inst, BLOCKS, group_count=24,
                                        powered=conflicts):
        fifteen.output(name, source, write)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for the generation checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    generate(parser.parse_args().write)
