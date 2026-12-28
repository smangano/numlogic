"""Independently recheck both initial greedy neighborhoods in pure Python."""

from collections import Counter
import json
from pathlib import Path

import replay
from direct import CUTS, LIMIT, product, certify, admits
from search import CODE, WORD, unpack


def check(start):
    n = start.states
    stats = {"merge": Counter(), "redirect": Counter()}
    for i, (zero, one) in enumerate(start.step):
        for wire, old in enumerate((zero, one, i)):
            counts = stats["merge" if wire == 2 else "redirect"]
            for new in range(n):
                if old == new:
                    continue
                counts["tested"] += 1
                j = replay.apply(CODE, start, [[i, wire, new]])
                if j.states >= n:
                    continue
                counts["smaller"] += 1
                try:
                    g = product(CODE, j, limit=LIMIT)
                    if admits(j.moves, g.edges, WORD):
                        counts["smaller_with_path"] += 1
                        continue
                    _, cuts = certify(CODE, j, g.witnesses, limit=CUTS)
                except OverflowError:
                    counts["smaller_over_limit"] += 1
                    continue
                raise ValueError(f"missed a reduction via {(i,wire,new)} with {len(cuts)} rows")
    return stats


if __name__ == "__main__":
    start = json.loads(Path(__file__).with_name("start.json").read_bytes())
    print(json.dumps(check(unpack(start["starts"]["reference"])), indent=2, sort_keys=True))
