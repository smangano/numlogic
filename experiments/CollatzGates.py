"""Small fixed-time programs for the shortcut Collatz map. Python 3.9+.

Run directly, or give a truth table in increasing input order, e.g.
    python3 -B experiments/CollatzGates.py 00010111
Only the program search uses the truth table. Execution takes p and z.
"""

from argparse import ArgumentParser

from CollatzPrefixControl import T, run


# Number of data bits -> (low program bits, total shortcut ticks).
FORMATS = {2: (6, 11), 3: (12, 22)}


def execute(p, z, width, ticks):
    """Put ordinary binary z immediately above the width-bit program."""
    return run(T, (z << width) | p, ticks)


def truth_table(p, bits):
    width, ticks = FORMATS[bits]
    return "".join(str(execute(p, z, width, ticks) % 2) for z in range(1 << bits))


def programs(bits):
    """Retain the first positive program for each distinct truth table."""
    width, _ = FORMATS[bits]
    found = {}
    for p in range(1, 1 << width):
        found.setdefault(truth_table(p, bits), p)
    assert len(found) == 1 << (1 << bits)
    return found


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", help="4 or 8 bits, starting at input 0")
    table = parser.parse_args().table
    if table is not None:
        if len(table) not in (4, 8) or set(table) - {"0", "1"}:
            parser.error("Use four or eight binary digits, for example 1110 for NAND.")
        bits = 2 if len(table) == 4 else 3
        width, ticks = FORMATS[bits]
        p = programs(bits)[table]
        print(f"Program {p} ({p:0{width}b}), {ticks} ticks")
        print(f"Output for inputs 0 through {len(table)-1}: {truth_table(p, bits)}")
        return

    for bits, (width, ticks) in FORMATS.items():
        print(f"{bits} inputs, {width} program bits, {ticks} ticks: "
              f"{len(programs(bits))} distinct tables")
    assert truth_table(33, 2) == "1110"       # NAND
    assert truth_table(236, 3) == "00010111"  # majority
    assert truth_table(188, 3) == "01101001"  # XOR

    print("Full adder with program 7919 and 24 ticks")
    print(" A B Cin    Seed   Final   Cout Sum")
    for z in range(8):
        a, b, carry_in = z >> 2, (z >> 1) & 1, z & 1
        y = execute(7919, z, 13, 24)
        carry_out, total_bit = divmod(y % 4, 2)
        assert y % 4 == a + b + carry_in
        print(f" {a} {b}  {carry_in}    {7919+(z<<13):5d}  {y:6d}     {carry_out}   {total_bit}")


if __name__ == "__main__":
    main()
