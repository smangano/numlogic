"""Lossless post-run storage for the two completed D1 screen logs.

    python3 -B archive.py restore NEW_DIR
    python3 -B archive.py pack ORIGINAL_DIR NEW_ARCHIVE

Use the frozen interpreter (CPython 3.15.2, zlib 1.2.12 on the Studio) to
reproduce the gzip bytes. The CLI checks the JSONL hashes recorded here and
the gzip hashes in checkpoint.json. If only compression differs, the files
remain available but the checkpoint check fails. CLI CPU times cover archival
postprocessing, separate from the D1 experiment.

The XZ payload has one little-endian (tag, tried, index) record per raw
proposal followed by one per fitting survivor in challenge order. Tags
0..4 count failures. Index is the zero-based first witness row for failures
and the original proposal ID for aliases. Unused fields are zero. The
frozen grammar and sampler provide proposal text, order and panel rows.
No scanner evaluation, membership query or proof search runs here.
"""
import argparse
import gzip
import hashlib
import json
import lzma
from pathlib import Path
from random import Random
from struct import Struct
import time

import diagnostic as d
import probes
import syntax


ARCHIVE = d.HERE / "release" / "screens.xz"
RECORD = Struct("<BHI")
ALIAS = 5
DISCARD = {6: "no_positive_tick", 7: "missing_variable", 8: "missing_table"}
REASONS = {name: code for code, name in DISCARD.items()}
# SHA-256 of the original decompressed bytes, including every newline.
PLAIN = {
    "fit": "38642affba7f269622f9a2de259e43fe52b5b1ac7b74e9df47103968784c95d3",
    "challenge": "d07a771663726155910ece72225815f58678b06758f578dbc18d9cdf9655b8d7",
}


def verify(folder):
    checkpoint = json.loads((d.HERE / "checkpoint.json").read_bytes())
    expected = {p["phase"]: p["sha256"] for p in checkpoint["phases"]}
    hashes = {}
    for phase, plain in PLAIN.items():
        path = folder / (phase + ".jsonl.gz")
        with gzip.open(path) as f:
            actual = hashlib.file_digest(f, "sha256").hexdigest()
        if actual != plain:
            raise ValueError(f"{phase} JSONL checksum mismatch")
        hashes[phase] = dict(jsonl=actual, gzip=d.digest(path))
    for phase, pair in hashes.items():
        if pair["gzip"] != expected[phase]:
            raise ValueError(f"Both JSONL hashes match but {phase} gzip differs from checkpoint")
    return hashes


def encode(source):
    pool = probes.Pool([], d.SEEDS["probes"])
    panels = {}
    data = bytearray()

    def screen(phase, claim, result):
        failures = result["failures"]
        index = 0
        if failures:
            key = claim[0], claim[3], phase
            if key not in panels:
                panels[key] = {row: i for i, row in enumerate(pool.rows(*key))}
            index = panels[key][tuple(result["witness"])]
        data.extend(RECORD.pack(failures, result["tried"], index))

    fit = d.lines(source / "fit.jsonl.gz")
    survivors = {}
    for i, _, claim in fit:
        j, event, value = next(fit)
        if j != i:
            raise ValueError("unpaired proposal")
        if event == "alias":
            data.extend(RECORD.pack(ALIAS, 0, value))
        elif event == "discard":
            data.extend(RECORD.pack(REASONS[value], 0, 0))
        elif event == "fit":
            screen(event, claim, value)
            if not value["failures"]:
                survivors[i] = claim
        else:
            raise ValueError("unexpected fit record")
    for i, event, value in d.lines(source / "challenge.jsonl.gz"):
        if event != "challenge":
            raise ValueError("unexpected challenge record")
        screen(event, survivors.pop(i), value)
    if survivors:
        raise ValueError("incomplete challenge log")
    return data


def decode(data, out):
    records = RECORD.iter_unpack(data)
    pool = probes.Pool([], d.SEEDS["probes"])

    def screen(phase, claim, failures, tried, index):
        rows = pool.rows(claim[0], claim[3], phase)
        target = len(rows)
        if not (0 <= failures <= min(4, tried) and tried <= target
                and (tried == target or failures == 4)
                and (index < tried if failures else index == 0)):
            raise ValueError("invalid screen record")
        return dict(target=target, tried=tried, eligible=tried, out_of_scope=0,
                    repeated=0, unevaluated=target-tried, failures=failures,
                    complete=tried == target, witness=rows[index] if failures else None,
                    replayed=True if failures else None)

    def record():
        try:
            return next(records)
        except StopIteration:
            raise ValueError("short archive") from None

    survivors = []
    n = len(json.loads((d.HERE / "tables.json").read_bytes()))
    fit = d.Journal(out / "fit.jsonl.gz")
    try:
        for i, (cost, claim) in enumerate(syntax.generate(n, d.SEEDS["syntax"]), 1):
            fit.write(i, cost, claim)
            tag, tried, index = record()
            if tag == ALIAS:
                fit.write(i, "alias", index)
            elif tag in DISCARD:
                fit.write(i, "discard", DISCARD[tag])
            else:
                fit.write(i, "fit", screen("fit", claim, tag, tried, index))
                if not tag:
                    survivors.append((i, claim))
    finally:
        fit.close()

    Random(d.SEEDS["challenge"]).shuffle(survivors)
    challenge = d.Journal(out / "challenge.jsonl.gz")
    try:
        for i, claim in survivors:
            challenge.write(i, "challenge", screen("challenge", claim, *record()))
    finally:
        challenge.close()
    if next(records, None) is not None:
        raise ValueError("trailing archive records")


def pack(source, archive):
    hashes = verify(source)
    compressed = lzma.compress(encode(source))
    with archive.open("xb") as f:
        f.write(compressed)
    return hashes


def restore(out, archive=ARCHIVE):
    out.mkdir()
    decode(lzma.decompress(archive.read_bytes()), out)
    return verify(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = parser.add_subparsers(dest="action", required=True)
    unpack = actions.add_parser("restore")
    unpack.add_argument("out", type=Path)
    unpack.add_argument("--archive", type=Path, default=ARCHIVE)
    compress = actions.add_parser("pack")
    compress.add_argument("source", type=Path)
    compress.add_argument("archive", type=Path)
    args = parser.parse_args()
    if args.action == "pack":
        hashes = pack(args.source, args.archive)
    else:
        hashes = restore(args.out, args.archive)
    print(json.dumps(dict(action=args.action, hashes=hashes, archive=d.digest(args.archive),
                          post_run_cpu_seconds=time.process_time()), indent=2))


if __name__ == "__main__":
    main()
