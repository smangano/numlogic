"""Rebuild the offline inspection data and summarize the immutable run ledgers."""

from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LOCKED = HERE / "locked"
VERIFIED = HERE / "verified"


def require(ok):
    if not ok:
        raise ValueError("inconsistent pilot artifact")


def load(path):
    return json.loads(path.read_bytes())


def save(name, obj, write):
    path = VERIFIED / name
    data = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if write:
        path.write_bytes(data)
    else:
        require(path.read_bytes() == data)


def collect(write=False):
    manifest = load(LOCKED / "manifest.json")
    result, proofs = (load(VERIFIED / filename) for filename in ("comparison.json", "replay.json"))
    require(result["complete"] and proofs["complete"] and result["code"] == manifest["code"] == 1494)
    require(len(manifest["runs"]) == len(result["runs"]) == 26)
    require(len(result["comparisons"]) == 24)
    scanner = [divmod(1494 // 6**i % 6, 2) for i in range(6)]
    view = dict(code=1494, scanner=scanner, complete=True, runs={}, readers={})
    certified = set()
    for cert in proofs["certificates"]:
        file = VERIFIED / (cert["module"]+".lean")
        require(cert["checked"] and sha256(file.read_bytes()).hexdigest() == cert["sha256"])
        certified.update(cert["keys"])
    require(certified == {name+"-"+b for name in result["runs"] for b in ("16", "32", "64")})
    joins = {"neutral": Counter(), "evolution": Counter()}
    for entry in manifest["runs"]:
        name = entry["name"]
        data = gzip.decompress((LOCKED / (name+".json.gz")).read_bytes())
        require(sha256(data).hexdigest() == entry["sha256"])
        obj = json.loads(data)
        summary = result["runs"][name]
        champions = summary["champions"]
        require(entry["winners"] == obj["winners"] == {b: c["id"] for b, c in champions.items()})
        log = obj["attempts"]
        parents = {r["id"]: r for r in log if r["status"] == "admitted"}
        require(len(parents) == len(obj["archive"]) == entry["distinct"])
        lineage = {}
        todo = list(entry["winners"].values())
        while todo:
            uid = todo.pop()
            if uid not in lineage:
                a = parents[uid]
                lineage[uid] = {k: a[k] for k in ("attempt", "kind", "parents")}
                todo.extend(a["parents"])
        view["runs"][name] = dict(champions=champions, lineage=lineage)
        cells, languages, counts = set(), {}, set()
        for rec in obj["archive"]:
            mem = len(rec["reader"]["step"])
            languages[rec["id"]] = rec["missing"]
            counts.add(rec["A"])
            cells.add((rec["missing"], next(b for b in (16, 32, 64) if mem <= b)))
            if rec["id"] in lineage:
                detail = {k: rec[k] for k in ("reader", "witnesses", "potential", "cycle",
                                             "rate", "K", "A")}
                require(view["readers"].setdefault(rec["id"], detail) == detail)
        for row in log:
            if row["kind"] == "join":
                cnt = joins[obj["arm"]]
                cnt[row["status"]] += 1
                if row["status"] == "admitted":
                    a, b = (languages[p] for p in row["parents"])
                    if languages[row["id"]] & ~(a | b):
                        cnt["extra_short_exclusion"] += 1
        sampled = set(p for a in log for p in a["parents"])
        print(name, " ".join(f"{v['rate']}@{v['total']}" for v in champions.values()),
              f"cells={len(cells)} signatures={len(set(languages.values()))} A={sorted(counts)}",
              f"parents={len(sampled)} joins={len(summary['joins'])}",
              f"rate-improving joins={sum(j['beats_both_rates'] for j in summary['joins'])}")
    print("join counts", joins)
    for cap in (16, 32, 64):
        rows = [x for x in result["comparisons"] if x["band"] == cap]
        for control in ("direct", "neutral", "random"):
            counts = Counter()
            for x in rows:
                baseline = (min(map(Fraction, x["direct_rates"])) if control == "direct"
                            else Fraction(x["paired"][control]))
                rate = Fraction(x["rate"])
                counts["win" if rate < baseline else "loss" if rate > baseline else "tie"] += 1
            print(cap, control, dict(counts))
        print(cap, "forward", dict(Counter(x["forward"]["status"] for x in rows)),
              "reverse", dict(Counter(x["reverse"]["status"] for x in rows)))
    save("view.json", view, write)


if __name__ == "__main__":
    collect(write=sys.argv[1:] == ["--write"])
