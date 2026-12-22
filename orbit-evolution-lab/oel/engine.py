"""One isolated search slot. The worker API has no scanner identifiers."""

import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

from . import driver, fixed, weighted_kernel
from ._worker import command
from .generate import Search, canonical
from .interpreter import ResourceLimit, measure
from .record import ROOT, cpu
from .scanner import orbit, table
from .shapes import translate


def _sample(tree, rows, probes, item):
    """Return the first failed seed. This never supplies positive evidence."""
    fn = measure(tree, rows)
    op, _, *params = tree[-1]
    for x in probes:
        score = fn(x)
        item["signature"].append(score)
        if op == "forall":
            passed = score
        else:
            k, p, *tail = [a[1] for a in params]
            if not p or score < 0:
                return x
            path = orbit(rows, x, k+p)
            if op == "bound":
                passed = score >= x.bit_length() and (
                    path[k] < 1 << (p + tail[0]) or fn(path[-1]) <= fn(path[k]))
            else:
                repeat = path[-1] == path[k]
                if op == "split":
                    passed = repeat if score <= tail[0] else fn(path[1]) < score
                else:
                    passed = repeat or fn(path[1]) < score
        if not passed:
            return x
        item["survived"] += 1
    return None


def isolated(rows, tree, packet):
    """Replay the translation and packet in a process that has no run history."""
    with TemporaryDirectory(prefix="oel-replay-") as folder:
        paths = []
        for name, value in (("rows", rows), ("tree", tree), ("evidence", packet)):
            path = Path(folder) / (name + ".json")
            path.write_text(canonical(value), encoding="utf-8")
            paths.append(path)
        proc = subprocess.run(command("replay", *paths), pass_fds=weighted_kernel.pass_fds(),
                              cwd=ROOT, text=True, capture_output=True, timeout=360)
        if proc.returncode:
            raise RuntimeError(f"replay failed: {proc.stderr[:512]}")
        return json.loads(proc.stdout)


class ProbeAudit:
    """One uniform index in each block, chosen independently of search."""

    def __init__(self, seed, settings):
        if settings["block"] != 100 or type(settings["seed"]) is not int:
            raise ValueError("expected the frozen one-percent audit")
        self.random = random.Random(f'oel.probe.v2/{settings["seed"]}/{seed}')
        self.n = 0

    def select(self):
        if self.n % 100 == 0:
            self.selected = self.random.randrange(100)
        chosen = self.n % 100 == self.selected
        self.n += 1
        return chosen


def evaluate_proposal(rows, item, probes, deadline=float("inf"), audit=None):
    """Fill the evidence record in place. Do not trust a producer verdict."""
    tree = item["tree"]
    item.update(verdict="timeout", checker="none", signature=[], survived=0, sample_ms=0,
                production_ms=0, checking_ms=0, library_ms=0)
    start = cpu()
    if start >= deadline:
        return
    candidate = translate(tree, rows)
    item["kind"] = candidate["method"] if candidate else "unsupported"
    try:
        witness = _sample(tree, rows, probes, item)
    except ResourceLimit as exc:
        item.update(verdict="resource", limit=exc.resource)
        return
    finally:
        item["sample_ms"] = 1000*(cpu()-start)
    if witness is not None:
        item["failed_seed"] = witness
    if cpu() >= deadline:
        return
    if candidate is None:
        item.update(verdict="unsupported", detail="No exact translation for this statement.")
        return
    if witness is not None and audit is not None:
        item["probe_audit"] = audit.select()
        if not item["probe_audit"]:
            # A local miss only. Retain the original program, feedback and
            # first failing seed without claiming an independent verdict.
            item["verdict"] = "screened"
            return
    begin = cpu()
    packet = driver.produce(candidate, [] if witness is None else [witness])
    item.update(production_ms=1000*(cpu()-begin), packet=packet)
    if cpu() >= deadline and not item.get("probe_audit"):
        return
    begin = cpu()
    result = isolated(rows, tree, packet)
    item.update(checking_ms=1000*(cpu()-begin), result=result, checker=result["checker"])
    if result["verdict"] not in {"verified", "refuted", "unsupported"}:
        raise RuntimeError(f"producer and referee disagree: {result}")
    if witness is not None and (result["verdict"] != "refuted" or int(result["trace"][0]) != witness):
        raise RuntimeError("interpreter witness and replay disagree")
    if cpu() < deadline:
        item["verdict"] = result["verdict"]


def slot(data, method, seconds, seed, probes, *, library=(), work_limit=None, audit=None):
    """Single-worker CPU includes children. Work limit supports deterministic tests."""
    start = cpu()
    rows = table(data)
    if type(seconds) not in (int, float) or not 0 < seconds <= 3600:
        raise ValueError("invalid CPU limit")
    deadline = start + seconds
    if method == "Fixed":
        return fixed.search(rows, seconds)
    search = Search(method, random.Random(seed), library)
    sampler = ProbeAudit(seed, audit) if audit is not None else None
    attempts = []
    verdict = "timeout"
    while cpu() < deadline:
        if work_limit is not None and len(attempts) >= work_limit:
            verdict = "work_limit"
            break
        begin = cpu()
        item = search.draw()
        item["generation_ms"] = 1000*(cpu()-begin)
        attempts.append(item)
        evaluate_proposal(rows, item, probes, deadline, sampler)
        if cpu() >= deadline:
            item["verdict"] = "timeout"
            break
        begin = cpu()
        previous = search.library.copy()
        search.feedback(item)
        item["library_ms"] = 1000*(cpu()-begin)
        if cpu() >= deadline:
            search.library = previous
            item["verdict"] = "timeout"
            break
        if item["verdict"] == "verified":
            verdict = "verified"
            break
    elapsed = cpu()-start
    if elapsed >= seconds:
        verdict = "timeout"
        if attempts and attempts[-1]["verdict"] == "verified":
            attempts[-1]["verdict"] = "timeout"
    exported = search.library if method in {"Directed", "Inherit"} else []
    return dict(verdict=verdict, cpu_ms=elapsed*1000, overrun_ms=max(0, elapsed-seconds)*1000,
                attempts=attempts, library=exported)


if __name__ == "__main__":
    # No review data, example paths, control IDs or historical labels cross
    # this boundary. This command consumes a trusted local run specification.
    request = json.load(sys.stdin)
    print(canonical(slot(**request)))
