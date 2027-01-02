"""Replay the two finite A4 counterexamples. No search, execution of agents, or model access.

Use the native state numbering for each machine. Only the count of 01 in the
middle block matters, since 11 copies itself without moving the scanner.
Power the action on the three states by squaring. Keep both ends explicit.
"""
from . import d222tasks, scanner

# Claude's PR 182 review, t = 64. The last entry is the claimed width gap.
CASES = ((13820, 24595658764946068821, 67), (40554, 30744573456182586026, 64))


def scan(rows, q, low_first):
    word = []
    for b in low_first:
        q, out = rows[2*q+b]
        word.append(out)
    return q, word


def pair_action(rows):
    action = []
    for q in range(3):
        if scan(rows, q, [1, 1]) != (q, [1, 1]):
            raise ValueError("11 is not inert")
        r, bits = scan(rows, q, [0, 1])
        if bits not in ([0, 1], [1, 1]):
            raise ValueError("middle is not closed")
        action.append((r, int(bits == [0, 1])))
    return action


def repeat(action, q, n):
    # An entry is (exit state, number of 01 pairs emitted).
    emitted = 0
    while n:
        if n % 2:
            q, count = action[q]
            emitted += count
        action = [(action[r][0], k + action[r][1]) for r, k in action]
        n //= 2
    return q, emitted


def widths(code, ones, n, ticks):
    if not (ones >= ticks >= 0 and n > 0):
        raise ValueError("need one low bit per tick and a nonempty middle")
    rows = scanner.table(d222tasks.rows(code))
    action = pair_action(rows)
    prefix, tail = [1]*ones, []
    length = 2*n
    result = [ones + length]
    for _ in range(ticks):
        q, out = scan(rows, 0, prefix)
        prefix = out[1:]
        q, n = repeat(action, q, n)
        _, tail = scan(rows, q, tail + [0, 0])
        while tail and tail[-1] == 0:
            tail.pop()
        # Even if the explicit tail is empty, the middle ends in a one.
        result.append(len(prefix) + length + len(tail))
    return result


if __name__ == "__main__":
    for code, n, gap in CASES:
        x = widths(code, 65, n, 64)[-1]
        y = widths(code, 64, n, 64)[-1]
        print(f"{code}   n={n}   x width={x}   y width={y}   gap={x-y}")
        if x-y != gap or x-y < 64:
            raise SystemExit("width calculation disagrees")
