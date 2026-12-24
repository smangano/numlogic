"""Solver-free, post-learning checks for the two alternating-tail controls.

Compare the learned DFA to lean/SmallMachineAlternatingTail.lean on all
words, then verify the obligations by finite products even if they differ.
"""
import argparse
from collections import deque
import json
from pathlib import Path

from SmallMachineArithmetic import dec, require, zero_tail

DATA = Path(__file__).resolve().parents[1] / "results" / "inductive-countdown.json"
ALPHABET = "01#"

# Tail accepts (epsilon | [01]*1)#(01)*. State 2 alone accepts.
TAIL = ((1, 0, 2), (1, 0, 4), (3, 4, 4), (4, 2, 4), (4, 4, 4))
# Post-hoc description of the 14252 run. Before # a second consecutive
# zero restores the state that permits the marker.
EVEN = (TAIL[0], (0, 0, 4), *TAIL[2:])
# Syntax accepts [01]*#(epsilon | [01]*1) in states 2 and 3. State 2
# alone recognizes the initial words (epsilon | [01]*1)#, including zero.
SYNTAX = ((1, 0, 2), (1, 0, 3), (4, 3, 5), (4, 3, 5), (4, 3, 5), (5, 5, 5))


def reachable(start, edges):
    """Visit each reachable product state once, with a shortest witness."""
    queue = deque([(start, "")])
    seen = {start}
    while queue:
        state, word = queue.popleft()
        yield state, word
        for letter, target in edges(state):
            if target not in seen:
                seen.add(target)
                queue.append((target, word + letter))


def compare(rows, accept):
    def edges(state):
        reader, tail, even, syntax = state
        for col, letter in enumerate(ALPHABET):
            yield letter, (rows[reader][col], TAIL[tail][col], EVEN[even][col],
                           SYNTAX[syntax][col])

    witnesses = {}
    errors = {}
    for (reader, tail, even, syntax), word in reachable((0, 0, 0, 0), edges):
        if (reader in accept) != (tail == 2):
            witnesses.setdefault("Tail only" if tail == 2 else "learned only", word)
        if (reader in accept) != (even == 2):
            witnesses.setdefault("difference from even-zero rule", word)
        if syntax == 2 and reader not in accept:
            errors.setdefault("missing initial", word)
        if syntax not in (2, 3) and reader in accept:
            errors.setdefault("malformed accepted", word)
    for direction in ("Tail only", "learned only", "difference from even-zero rule"):
        print(f"  {direction}: {witnesses.get(direction)!r}")
    require(not errors, str(errors))


def advance(table, rows, accept):
    """Pair a word with its next configuration, aligning their markers."""
    tail = zero_tail(table)
    require(all(table[q, 1][1] == 1 for q in range(3)), "Need final ones preserved")

    def edges(state):
        if state is None:
            # At least one bit before #. Discard its output.
            for b in range(2):
                yield str(b), (rows[0][b], table[0, b][0], 0, None)
            return
        src, q, dst, end = state
        if end is None:
            yield "#", (rows[src][2], q, rows[dst][2], True)
        for b in range(2):
            r, out = table[q, b]
            yield str(b), (rows[src][b], r, rows[dst][out], None if end is None else bool(b))

    for state, word in reachable(None, edges):
        if state is None:
            continue
        src, q, dst, end = state
        if not end or src not in accept:
            continue
        # Above # every nonempty legal input ends in a 1, hence so does
        # the emitted part. Only the scanner's exact zero tail is missing.
        extra = tail[q]
        while extra:
            dst = rows[dst][extra & 1]
            extra >>= 1
        require(dst in accept, f"Advance fails from {word!r}")


def terminal(table, rows, accept):
    """Compare the output streams of F and F^3 on every accepted #word."""
    def feed(pipe, bit):
        if pipe is None:  # mismatch already witnessed
            return None
        states, pending = pipe
        updated = []
        for q in states:
            q, bit = table[q, bit]
            updated.append(q)
            if len(updated) == 1 and len(states) > 1:
                pending += (bit,)
        # Each scanner discards its first output, starting the next
        # scanner one digit later. F^3 thus lags F by exactly two bits.
        if len(updated) < 3:
            updated.append(0)
        if len(pending) == 3:
            if bit != pending[0]:
                return None
            pending = pending[1:]
        return tuple(updated), pending

    def edges(state):
        reader, pipe, _ = state
        for b in range(2):
            yield str(b), (rows[reader][b], feed(pipe, b), bool(b))

    start = (rows[0][2], ((0,), ()), True)
    for (reader, pipe, end), word in reachable(start, edges):
        if not end or reader not in accept:
            continue
        # A repeated pipeline state on the infinite zero extension
        # settles every remaining output bit, including growing tails.
        seen = set()
        while pipe not in seen:
            require(pipe is not None, f"Return fails from #{word}")
            seen.add(pipe)
            pipe = feed(pipe, 0)


def check(record):
    code, dfa = record["code"], record["dfa"]
    rows, accept = dfa["rows"], dfa["accept"]
    require(isinstance(rows, list) and rows and isinstance(accept, list), "Invalid DFA")
    require(all(isinstance(row, list) and len(row) == 3 for row in rows), "Expected 01# rows")
    require(all(type(q) is int and 0 <= q < len(rows) for row in rows + [accept] for q in row),
            "Invalid state index")
    print(f"{code}, {len(rows)} states")
    table = dec(code, 3)
    compare(rows, accept)
    advance(table, rows, accept)
    terminal(table, rows, accept)
    print("  Verified syntax, initial, advance and return at all widths")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json", nargs="?", type=Path, default=DATA)
    records = json.loads(parser.parse_args().json.read_text())
    require(sorted(r["code"] for r in records) == [9450, 14252], "Expected both controls")
    for record in records:
        check(record)


if __name__ == "__main__":
    main()
