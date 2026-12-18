"""Small checks for arbitrary-width addition in the shortcut Collatz map.

Run with python3 -B experiments/CollatzAddition.py. The separate-fields
construction uses exponentially many actual ticks, so keep that demo small.
"""

from CollatzPrefixControl import T, run


def cell_seed(a, b, carry=0):
    """Encode each column separately. There is no carry between columns here."""
    if min(a, b) < 0 or carry not in (0, 1):
        raise ValueError("Expected unsigned operands and a single carry bit")
    x = 1 | (carry << 1)
    for i in range(max(a.bit_length(), b.bit_length())):
        pair = (((a >> i) & 1) << 1) | ((b >> i) & 1)
        digit = (0, 1, 1, 2)[pair]
        x |= digit << (3 + 2*i)
    return x


def read_cells(y):
    """Select bits 2, 4, 6, ... of the first iterate, including overflow."""
    result = 0
    for pos in range(2, y.bit_length(), 2):
        result |= ((y >> pos) & 1) << (pos//2 - 1)
    return result


def padding(n):
    """Choose s so that 3**s is 1+B modulo B**2, with B = 2**(n+2)."""
    if n < 1:
        raise ValueError("Expected a positive width")
    B = 1 << (n+2)
    k = 1 << n
    c = pow(3, k, B*B) // B
    return k * pow(c, -1, B)


def separate_fields(a, b, n):
    """Concatenate the raw operands and padding, then run the literal orbit."""
    if n < 1 or not (0 <= a < 1 << n and 0 <= b < 1 << n):
        raise ValueError("Operands must fit the specified positive width")
    s = padding(n)
    m = n+2
    x = (b << (s+m+1)) | (a << (s+1)) | ((1 << s) - 1)
    y = run(T, x, s)
    return (y >> (m+1)) & ((1 << (n+1)) - 1)


def main():
    for a, b in [(7, 0), (7, 1)]:
        x = cell_seed(a, b)
        y = T(x)
        print(f"{a} + {b}: {x} -> {y} ({y:b}), selected bits {read_cells(y):04b}")

    for n in range(1, 5):
        for a in range(1 << n):
            for b in range(1 << n):
                for carry in (0, 1):
                    assert read_cells(T(cell_seed(a, b, carry))) == a + b + carry
                assert separate_fields(a, b, n) == a + b
        print(f"Width {n}: all {4**n} pairs passed, separate fields used {padding(n)} ticks")

    a = (1 << 1024) - 1
    assert read_cells(T(cell_seed(a, 0))) == a
    assert read_cells(T(cell_seed(a, 1))) == 1 << 1024
    print("The one-step layout passed a 1024-column carry chain.")


if __name__ == "__main__":
    main()
