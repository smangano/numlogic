"""Find and replay routes to the positive loop of notes/switch-approach.md."""

from switch_paths import shortcut
from switch_zero import blocks, replay, walk


def forward(Q, x):
    """Each choice gives a pair of ticks, subject to the first carry guard."""
    first = shortcut(x)
    for a in range(int(first >= Q), 2):
        m = (first + a * (Q // 2)) % Q
        yield shortcut(m) % Q, a


def backward(Q, y):
    """List every legal (predecessor, control) without building the graph."""
    # The uncontrolled second tick can halve or triple, possibly wrapping.
    mids = [2*y] if 2*y < Q else []
    for num in (2*y-1, 2*y+2*Q-1):
        if 0 <= num < 3*Q and num % 3 == 0:
            mids.append(num // 3)
    for m in mids:
        # Each parity fixes the predecessor modulo Q. The control is
        # the parity of the multiple of Q in 2m minus the affine branch.
        yield (2*m) % Q, (2*m) // Q
        x = ((2*m-1) * pow(3, -1, Q)) % Q
        diff = (2*m-3*x-1) // Q
        if diff != -2:  # excluded zero control with carry 2
            yield x, diff % 2


def route(Q, x, y):
    """Grow the smaller frontier by one full layer until the two meet."""
    if x == y:
        return ""
    left, right = {x: ""}, {y: ""}
    front, rear = [x], [y]
    while front and rear:
        layer = []
        if len(front) <= len(rear):
            for z in front:
                for w, a in forward(Q, z):
                    if w in left:
                        continue
                    left[w] = left[z] + str(a)
                    if w in right:
                        return left[w] + right[w]
                    layer.append(w)
            front = layer
        else:
            for z in rear:
                for w, a in backward(Q, z):
                    if w in right:
                        continue
                    right[w] = str(a) + right[z]
                    if w in left:
                        return left[w] + right[w]
                    layer.append(w)
            rear = layer
    return None


def check(k):
    Q = 1 << k
    A = (3*Q - 19) // 11
    assert 11*A + 19 == 3*Q
    into, back = route(Q, 0, A), route(Q, A, 0)
    assert into and back
    rows = walk(k, into + "10" + back)
    i = 2*len(into)
    assert rows[i] == rows[i+4] == A
    assert [x % 2 for x in rows[i:i+4]] == [1, 1, 1, 0]
    u = sum(x % 2 for x in rows[:i])
    v = sum(x % 2 for x in rows[i+4:])
    r = k // 2
    assert i >= 2*r and all(x % 2 == 0 for x in rows[:2*r])
    assert r <= len(into) - r + 2 + 4*3**max(u-1, 0)
    for n in range(1, r+1):
        odds = sum(x % 2 for x in rows[i-2*n:i])
        assert n <= 4*odds + 5 + 2*3**odds
    print(f"k={k}, A={A}, into {into} ({u-len(into):+d}), "
          f"back {back} ({v-len(back):+d}), {odds} odds in last {2*r} approach ticks")
    # Pick a block length that leaves at least one idle pair. Each
    # extra lap supplies three odds and one unit of positive weight.
    m = 256
    laps = (m-u-v) // 3
    assert laps > 0
    replay(k, *blocks(k, into + "10"*laps + back, m))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active")
    for k in range(2, 12):
        Q = 1 << k
        assert {(x, y, a) for x in range(Q) for y, a in forward(Q, x)} == {
            (x, y, a) for y in range(Q) for x, a in backward(Q, y)}
    for k in (5, 15, 25, 35):
        check(k)
