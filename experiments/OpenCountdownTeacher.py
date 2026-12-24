"""Exact teacher for width-changing countdowns and a disjunction of returns."""
from functools import lru_cache

from CountdownTeacher import Teacher, encode, explore

GOALS = {14252: (1, (2,)), 9450: (1, (2,)),
         13815: (3, (2, 13, 15)), 40374: (4, (1, 9, 10))}


class FailedGoal(Exception):
    """An initial word actually misses the stated finite list of returns."""


class PeriodTeacher(Teacher):
    def __init__(self, code):
        super().__init__(code)
        self.slack, self.periods = GOALS[code]

    @lru_cache(None)
    def tick(self, x):
        return super().tick(x)

    @lru_cache(None)
    def returns(self, y):
        """Direct evaluation for a concrete word, independent of streaming."""
        for _ in range(self.slack):
            y = self.tick(y)
        z = y
        for d in range(1, max(self.periods) + 1):
            z = self.tick(z)
            if d in self.periods and z == y:
                return True
        return False

    @lru_cache(None)
    def query(self, w):
        lo, mark, hi = w.partition("#")
        if not mark or "#" in hi or hi.endswith("0"):
            return False, None
        y = int((lo + hi)[::-1] or "0", 2)
        i = len(lo)
        target = encode(i - 1, self.tick(y)) if i else None
        z = y
        for _ in range(i):
            z = self.tick(z)
        # Backward propagation is exact for a finite countdown. Passing
        # one's own return test never forces a noninitial word positive.
        if not self.returns(z):
            if i == y.bit_length():
                raise FailedGoal(y)
            return False, target
        return (True if i == y.bit_length() else None), target

    @lru_cache(None)
    def pipe(self, state, b):
        """Discard each stage's first output. Retain the same d on every bit."""
        if state is None:
            return None
        active, fifo, live = state
        c = self.slack
        updated = []
        for j, q in enumerate(active, 1):
            q, b = self.table[q, b]
            updated.append(q)
            if j == c:
                base = b
            if j > c and j - c in live and len(fifo) >= j - c and b != fifo[c-j]:
                live = live - {j - c}
                if not live:
                    return None
        # On raw wire t, stage j's bit belongs at position t-j. To
        # compare c+d with c, look back d usable base bits before pushing.
        delay = max(live)
        if len(active) > c:
            fifo = (fifo + (base,))[-delay:]
        if len(updated) < c + delay:
            updated.append(0)
        return tuple(updated[:c + delay]), fifo, live

    def start(self):
        return (0,), (), frozenset(self.periods)

    def terminal(self, reader):
        # Only explore states with an accepting continuation above #.
        useful = set(reader.accept)
        while True:
            more = {q for q, row in enumerate(reader.rows)
                    if row[0] in useful or row[1] in useful}
            if more <= useful:
                break
            useful.update(more)

        def moves(key):
            q, state, _ = key
            for b in (0, 1):
                dest = reader.rows[q][b]
                if dest in useful:
                    yield str(b), (dest, self.pipe(state, b), b == 1)

        start = reader.rows[0][2], self.start(), True
        for (q, state, legal), w in explore(start, moves):
            if legal and q in reader.accept and self.fails_on_zeros(state):
                return "#" + w
        return None
