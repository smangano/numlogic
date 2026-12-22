"""M14 bare-table run and independent replay of the four known controls.

Search from this directory with python3 -B rediscover.py --out NEW_DIRECTORY
(SciPy required). Replay with python3 -B rediscover.py --verify examples
(standard library only). The M11–13 modules and archives remain frozen.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import time

from oel import driver, scanner
from oel.__main__ import read
from oel.record import save

PLAN = Path(__file__).resolve().parent / "protocol/regeneration.json"
FROZEN = "bbd7bcf77e652dcaf4df7f333f99b84c0cd932c4addd69d59d8a3689763ce09e"
SUMMARY = "rediscovery.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def machines():
    if digest(PLAN) != FROZEN:
        raise ValueError("changed M14 plan")
    return read(PLAN)["machines"]


def decode(machine):
    return [list(divmod(machine // 6**i % 6, 2)) for i in range(6)]


def propose(rows):
    """Same schedule on every scanner. No identifiers or stored solutions."""
    from oel import rank_search
    packet, binary = rank_search.search(rows)
    counts = {"binary": binary}
    if packet is None:
        from oel import price_search
        packet, counts["priced"] = price_search.search(rows)
    return packet, counts


def check(rows, packet):
    """Check the claim for the requested scanner without loading either search."""
    if (type(packet) is not dict or set(packet) != {"format", "kind", "candidate", "body"}
            or packet["kind"] != "proof" or type(packet["candidate"]) is not dict):
        raise ValueError("expected a proof packet")
    claim = packet["candidate"]
    if set(claim) != {"format", "method", "args", "rows"} or scanner.table(
            claim["rows"]) != scanner.table(rows):
        raise ValueError("wrong scanner or claim")
    args = claim["args"]
    if claim["method"] == "binary":
        if driver.check(claim, packet)["verdict"] != "verified":
            raise ValueError("unverified binary proof")
        size = len(args["rank"]) // 2
        nodes = len(packet["body"]["states"])
        delay, gap = args["delay"], args["period"]
        if size > 3 or delay + gap > 4:
            raise ValueError("binary proof outside M14 limits")
    elif (claim["method"] == "priced" and claim["format"] == "oel.m14.claim.v1"
          and packet["format"] == "oel.m14.evidence.v1"):
        from oel import priced
        priced.check(scanner.table(rows), args, packet["body"])
        size, delay, gap = len(args["end"]), 0, args["gap"]
        nodes = len(packet["body"]["nodes"])
    else:
        raise ValueError("unexpected method or version")
    return dict(verdict="verified", method=claim["method"], states=size,
                delay=delay, gap=gap, nodes=nodes)


def totals(counts, method):
    """Sanity-check accounting. Only a new run can reproduce the search costs."""
    expected = {"binary"} if method == "binary" else {"binary", "priced"}
    if type(counts) is not dict or set(counts) != expected:
        raise ValueError("incorrect stage list")
    common = {"attempts", "submitted", "verified", "unsupported"}
    for name, c in counts.items():
        fields = {"refuted"} if name == "binary" else {
            "dominated", "sample_lp", "sample_infeasible", "fallback_lp", "fallback_no_fit"}
        if (type(c) is not dict or set(c) != common | fields
                or not all(type(v) is int and v >= 0 for v in c.values())
                or c["verified"] != int(method == name)
                or c["submitted"] != c["unsupported"] + c["verified"] + c.get("refuted", 0)):
            raise ValueError("inconsistent counts")
        if name == "binary":
            total = 10 * (4 + 12*16 + 216*64)
            if (not c["submitted"] <= c["attempts"] <= total
                    or (method != "binary" and c["attempts"] != total)):
                raise ValueError("inconsistent binary counts")
        else:
            # Each shape is screened out, or triggers one sample submission
            # and possibly a second submission from the fallback LP.
            fits = c["attempts"] - c["dominated"] - c["sample_infeasible"]
            if (not c["fallback_no_fit"] <= c["fallback_lp"] <= fits
                    or not c["sample_infeasible"] <= c["sample_lp"] <= 2*c["attempts"]
                    or c["submitted"] != fits + c["fallback_lp"] - c["fallback_no_fit"]):
                raise ValueError("inconsistent pricing counts")
    return {k: sum(c[k] for c in counts.values()) for k in ("attempts", "submitted")}


def inspect(root, machine, record):
    path = Path("m14") / f"{machine}.json"
    if (type(record) is not dict or record.get("file") != str(path)
            or record.get("sha256") != digest(root / path)
            or type(record.get("milliseconds")) is not int or record["milliseconds"] < 0):
        raise ValueError("wrong path, digest or timing")
    rows = decode(machine)
    info = check(rows, read(root / path))
    info.update(machine=machine, rows=rows, **totals(record.get("counts"), info["method"]))
    for k, v in info.items():
        if json.dumps(record.get(k)) != json.dumps(v):
            raise ValueError(f"wrong {k} for {machine}")
    print(machine, info["method"], "states", info["states"], "delay", info["delay"],
          "gap", info["gap"], "nodes", info["nodes"], "verified", flush=True)


def verify(root):
    targets = machines()
    summary = read(root / SUMMARY)
    if (type(summary) is not dict or summary.get("format") != "oel.rediscovery.v1"
            or summary.get("plan") != FROZEN or type(summary.get("results")) is not list
            or len(summary["results"]) != len(targets)):
        raise ValueError("expected all four M14 results")
    for machine, result in zip(targets, summary["results"]):
        inspect(root, machine, result)


def run(root):
    import scipy
    targets = machines()
    root.mkdir(parents=True, exist_ok=False)
    (root / "m14").mkdir()
    report = dict(format="oel.rediscovery.v1", plan=FROZEN,
                  python=platform.python_version(), scipy=scipy.__version__, results=[])
    for machine in targets:
        print("Starting", machine, flush=True)
        rows = decode(machine)
        start = time.perf_counter()
        packet, counts = propose(rows)
        elapsed = round(1000 * (time.perf_counter() - start))
        result = dict(machine=machine, rows=rows, milliseconds=elapsed, counts=counts)
        if packet is None:
            result.update(verdict="unresolved", method="none", states=0, delay=0, gap=0,
                          **totals(counts, "none"))
            report["results"].append(result)
            save(root / SUMMARY, report)
            raise SystemExit(f"stopped at {machine}: exhausted M14 schedule")
        path = Path("m14") / f"{machine}.json"
        (root / path).write_text(json.dumps(packet, separators=(",", ":")) + "\n", encoding="utf8")
        info = check(rows, read(root / path))
        result.update(info, file=str(path), sha256=digest(root / path),
                      **totals(counts, info["method"]))
        inspect(root, machine, result)
        report["results"].append(result)
        save(root / SUMMARY, report)
        print(elapsed, "ms", counts, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="new directory for search results")
    mode.add_argument("--verify", type=Path, help="replay saved proofs without SciPy")
    options = parser.parse_args()
    if options.out:
        run(options.out)
    else:
        verify(options.verify)
