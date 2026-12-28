"""Targeted refinement with no suffix reference, prior reader or archive."""

from pathlib import Path
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "groupings-matched"))
from direct import BEAM_END, FLAT, ROUNDS, WIDTH, Construction, proposals, split, table_key


def rank(entry):
    joint = entry.graph.joint
    return entry.paths, joint.states, table_key(joint)


def solve(code, word):
    """Return the proposal log and all distinct winners of the first successful round.

    Reuse the original proposal order and exact graph checker. The initial
    observation costs one attempt. A truncated round retains any hits so far.
    """
    search = Construction(code, word)
    base = search.offer(FLAT, "move")
    if base is None:
        raise ValueError("base cost exceeded")
    if not base.paths:
        return search.log, [base]

    visited = {base.graph.joint}
    frontier = [base]
    for _ in range(ROUNDS):
        winners, children = [], []
        for parent in frontier:
            for src, dests in proposals(parent.graph, word, parent.layers):
                if len(search.log) >= BEAM_END:
                    return search.log, sorted(winners, key=rank)
                raw = split(parent.graph, (src,), dests)
                child = search.offer(raw, "split", parent.attempt, (src, dests))
                if child is None:
                    continue
                joint = child.graph.joint
                if joint in visited:
                    search.log[-1]["status"] = "duplicate"
                    continue
                visited.add(joint)
                if child.paths:
                    children.append(child)
                else:
                    winners.append(child)
        if winners or not children:
            return search.log, sorted(winners, key=rank)
        frontier = sorted(children, key=rank)[:WIDTH]
    return search.log, []
