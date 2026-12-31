"""Conjunction learning from anonymous Boolean implications. No domain imports."""


def choose(size, anchor, examples):
    """Return a mask minimal under deletion, or None.

    A set bit in an example denotes a failing test. A clause selected
    after a transition can fail only if some test failed before it.
    Eliminate unsupported bits until a fixed point. Each elimination
    preserves every feasible subset of the current mask.
    """
    root = 1 << anchor

    def close(mask):
        while mask & root:
            old = mask
            for before, after in examples:
                if not mask & before:
                    mask &= ~after
            if old == mask:
                return mask
        return None

    selected = close((1 << size)-1)
    if selected is None:
        return None
    for i in range(size):
        if selected & (1 << i):
            smaller = close(selected ^ (1 << i))
            if smaller is not None:
                selected = smaller
    return selected
