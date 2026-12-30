"""Check the D2.11 gap witnesses for scanner 14031 through the first zero."""
import csv

from . import d28, scanner


HEADER = ("gap", "route_h", "route_exit1", "route_time1", "route_exit2", "route_time2",
          "clock_h", "clock_exit1", "clock_time1", "clock_exit2", "clock_time2")
GAPS = 400
TIME_LIMIT = 4096
_ROWS = scanner.table(d28.decode(14031))


def _byte(q, value):
    """Take eight low-first transitions, retaining all eight emissions."""
    result = 0
    for i in range(8):
        q, out = _ROWS[2*q + ((value >> i) & 1)]
        result |= out << i
    return q, result


_TABLE = tuple(tuple(_byte(q, v) for v in range(256)) for q in range(3))


def _tick(x):
    # One extra byte supplies both flush zeros. scanner.table checked
    # that all subsequent zero inputs are silent in every starting state.
    buf = bytearray(x.to_bytes((x.bit_length()+7)//8 + 1, "little"))
    q = 0
    for i, v in enumerate(buf):
        q, buf[i] = _TABLE[q][v]
    return int.from_bytes(buf, "little") >> 1


def _read(path):
    rows = []
    with open(path, encoding="ascii", newline="") as stream:
        records = csv.reader(stream, strict=True)
        if tuple(next(records, ())) != HEADER:
            raise ValueError("unexpected D2.11 CSV header")
        for gap, fields in enumerate(records, 1):
            if len(fields) != len(HEADER) or any(not s.isdecimal() or len(s) > 4 for s in fields):
                raise ValueError(f"expected eleven decimal integers in row {gap}")
            row = tuple(map(int, fields))
            if row[0] != gap or gap > GAPS:
                raise ValueError("expected gaps 1 through 400 in order")
            rows.append(row)
    if len(rows) != GAPS:
        raise ValueError("expected gaps 1 through 400 in order")
    return rows


def _record(paths, gap, mode, pair):
    h, a, s, b, t = pair
    if not 1 <= h <= 127 or not h % 2:
        raise ValueError(f"expected an odd ending from 1 to 127 at {mode} gap {gap}")
    if a not in (1, 2) or b not in (1, 2):
        raise ValueError(f"invalid entrance at {mode} gap {gap}")
    if not (1 <= s <= TIME_LIMIT and 1 <= t <= TIME_LIMIT):
        raise ValueError(f"invalid first-hit time at {mode} gap {gap}")
    if (a == b if mode == "route" else s % 3 == t % 3):
        raise ValueError(f"no {mode} distinction at gap {gap}")
    for x, hit in ((h, (a, s)), (h << gap, (b, t))):
        if paths.setdefault(x, hit) != hit:
            raise ValueError(f"conflicting first hits for input {x} at {mode} gap {gap}")


def _check_hit(seed, entrance, ticks):
    x = seed
    for t in range(1, ticks + 1):
        previous, x = x, _tick(x)
        if x == 0:
            if t != ticks or previous != entrance:
                raise ValueError(f"input {seed} first hits zero at tick {t} via {previous}")
            return
    raise ValueError(f"input {seed} did not hit zero by tick {ticks}")


def verify(path):
    """Return the submitted integer tuples and counts after replaying each distinct start once."""
    try:
        rows = _read(path)
    except csv.Error as exc:
        raise ValueError("malformed D2.11 CSV") from exc
    paths = {}
    for row in rows:
        _record(paths, row[0], "route", row[1:6])
        _record(paths, row[0], "clock", row[6:11])
    for x, (entrance, ticks) in paths.items():
        _check_hit(x, entrance, ticks)
    return rows, dict(gaps=len(rows), routePairs=len(rows), clockPairs=len(rows),
                      uniquePaths=len(paths), uniqueTicks=sum(t for _, t in paths.values()),
                      maxTicks=max(t for _, t in paths.values()), maxInputBits=max(paths).bit_length())
