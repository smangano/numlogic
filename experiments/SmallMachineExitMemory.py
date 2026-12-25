"""Exact low-bit-first memory for eventual exit. Run from the repo root.

    python3 -B experiments/SmallMachineExitMemory.py
    python3 -B experiments/SmallMachineExitMemory.py --write

No orbit time limit. All widths use ordinary integer steps, including overflow.
"""

from array import array
import argparse
import csv
import io
from pathlib import Path


RESULTS = Path(__file__).resolve().parents[1] / "results/small-machine-exit-memory.csv"
CONTROLS = ("half", "double", "29127", "29132", "315", "23649", "14252", "T", "erase")
MAX_WIDTH = 20


def erase(x):
    """Erase one item per field. Set a bit above the second delimiter on mismatch."""
    field = 0
    removed = [0, 0]
    for k in range(0, x.bit_length(), 2):
        digit = (x >> k) & 3
        if digit == 3:
            field += 1
            if field == 2:
                if removed[0] and removed[1] and removed[0] != removed[1]:
                    x |= 1 << (k+3)
                break
        elif digit and not removed[field]:
            removed[field] = digit
            x ^= digit << k
    return x


def erase_binary(x):
    """Same rule as a binary scanner. Its only memory is the phase and five small fields."""
    field = low = pending = raw = 0
    removed = [0, 0]
    # The last input pair may be a delimiter. Finish the next pair and
    # emit its pending high bit. All later outputs on the zero tail vanish.
    for k in range(x.bit_length() + 3):
        bit = (x >> k) & 1
        if k % 2 == 0:
            out, low = pending, bit
        else:
            out, pending = low, bit
            if field == 2:
                if removed[0] and removed[1] and removed[0] != removed[1]:
                    pending = 1
                field = 3
            elif field < 2:
                if low and bit:
                    field += 1
                elif (low or bit) and not removed[field]:
                    removed[field] = low + 2*bit
                    out = pending = 0
        raw |= out << k
    return raw >> 1


def ticks(machine, size):
    """Compute F(x) for 0 <= x < size, without truncating the result."""
    if machine == "half":
        return array("I", (x // 2 for x in range(size)))
    if machine == "double":
        return array("I", (2*x for x in range(size)))
    if machine == "T":
        return array("I", ((3*x+1)//2 if x % 2 else x//2 for x in range(size)))
    if machine == "erase":
        return array("I", (erase(x) for x in range(size)))

    # SmallMachineSlow.lean, scan_step and tick_step. Precompute the whole
    # emitted integer for each possible state on every shorter suffix.
    table = [divmod(int(machine) // 6**j % 6, 2) for j in range(6)]
    tail = [bit + 2*table[2*q][1] for q, bit in table[::2]]
    for i, (q, bit) in enumerate(table[::2]):
        if tail[i] != bit + 2*tail[q]:
            raise ValueError("Inconsistent output on a zero tail")
    scan = [array("I", [value]) for value in tail]
    for x in range(1, size//2):
        for i in range(3):
            q, bit = table[2*i + x%2]
            scan[i].append(bit + 2*scan[q][x//2])
    # The first emission is discarded, leaving the scan of the high bits.
    return array("I", (scan[table[x%2][0]][x//2] for x in range(size)))


def exits(step, size):
    """Follow each new edge once. An active path that joins itself stays in range."""
    unseen, inside, outside = 2, 0, 1
    answer = bytearray([unseen]) * size
    for x in range(size):
        if answer[x] != unseen:
            continue
        path = []
        while x < size and answer[x] == unseen:
            path.append(x)
            answer[x] = inside  # provisional until this path ends
            x = step[x]
        if x >= size or answer[x] == outside:
            for y in path:
                answer[y] = outside
    return bytes(answer)


def row_counts(answers, n):
    """Each byte string is one complete truth table on the remaining high bits."""
    counts = []
    for k in range(n+1):
        stride = 1 << k
        counts.append(len({answers[p::stride] for p in range(stride)}))
    return counts


def check_equality(n, answers):
    """All pairs in the inequality restriction, including the padded widths."""
    m = n//4 - 1
    words = [sum((1 + ((x >> i) & 1)) << (2*i) for i in range(m))
             for x in range(1 << m)]
    delimiters = (3 << (2*m)) | (3 << (n - n%2 - 2))
    for u in words:
        for v in words:
            x = u | delimiters | (v << (2*m+2))
            if answers[x] != (u != v):
                raise ValueError((n, x, "inequality restriction"))


def check_small(machine, step):
    """Independent bit scan, naive per-seed orbits and binary tree of subfunctions."""
    if machine.isdecimal():
        for x in range(256):
            q = raw = 0
            for i in range(x.bit_length() + 2):
                j = 2*q + ((x >> i) & 1)
                q, out = divmod(int(machine) // 6**j % 6, 2)
                raw |= out << i
            if step[x] != raw >> 1:
                raise ValueError((machine, x, "tick"))
    for n in range(1, 9):
        size = 1 << n
        answers = exits(step, size)
        for seed in range(size):
            seen = set()
            x = seed
            while x < size and x not in seen:
                seen.add(x)
                x = step[x]
            if answers[seed] != (x >= size):
                raise ValueError((machine, n, seed, "exit"))
        nodes = list(answers)
        counts = row_counts(answers, n)
        for k in range(n, -1, -1):
            if counts[k] != len(set(nodes)):
                raise ValueError((machine, n, k, "row count"))
            half = len(nodes)//2
            nodes = list(zip(nodes[:half], nodes[half:]))


def report():
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(("machine", "width", "exit_seeds", "memory_bits", "peak_rows",
                     "first_peak_cut", "rows_by_cut_0_to_width"))
    for machine in CONTROLS:
        step = ticks(machine, 1 << MAX_WIDTH)
        check_small(machine, step)
        if machine == "erase":
            for x, y in enumerate(step):
                if erase_binary(x) != y:
                    raise ValueError((x, "one-bit delay"))
        for n in range(1, MAX_WIDTH+1):
            answers = exits(step, 1 << n)
            if machine == "erase" and n >= 4:
                check_equality(n, answers)
            counts = row_counts(answers, n)
            peak = max(counts)
            writer.writerow((machine, n, sum(answers), (peak-1).bit_length(), peak,
                             counts.index(peak), " ".join(map(str, counts))))
    return out.getvalue()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the result file")
    args = parser.parse_args()
    data = report()
    if args.write:
        RESULTS.write_text(data)
    elif RESULTS.read_text() != data:
        raise SystemExit("Computed results differ from the committed CSV")
    print(f"Checked {len(CONTROLS)} machines at widths 1 through {MAX_WIDTH}.")
