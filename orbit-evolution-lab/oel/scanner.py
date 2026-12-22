"""Independent scanner semantics for checking concrete witnesses."""


def table(data):
    if type(data) is not list or len(data) != 6:
        raise ValueError("expected six scanner rows")
    for pair in data:
        if (type(pair) is not list or len(pair) != 2 or
                any(type(n) is not int for n in pair) or
                pair[0] not in range(3) or pair[1] not in range(2)):
            raise ValueError("expected a state and an emission bit")
    rows = tuple(map(tuple, data))
    # Quantify over all starting states so the third-output check applies
    # at every later position too, including after a rename.
    for q in range(3):
        first = rows[2*q][0]
        second = rows[2*first][0]
        if rows[2*second][1]:
            raise ValueError("nonsilent scanner tail")
    return rows


def tick(rows, x):
    if type(x) is not int or x < 0:
        raise ValueError("expected a natural input")
    bits = bin(x)[:1:-1] if x else ""
    q, value = 0, 0
    for i, digit in enumerate(bits + "00"):
        q, out = rows[2*q + int(digit)]
        if i and out:
            value += 1 << (i-1)
    return value


def orbit(rows, x, steps):
    values = [x]
    for _ in range(steps):
        values.append(tick(rows, values[-1]))
    return values
