"""Lower bounds on hidden letters for square substitutions on the 1494 tree.

Run with python3 -B experiments/SmallMachine1494Tiles.py.

Fix k and suppose a hidden array h on nonnegative pairs has a fixed k by k
substitution, so h(kn+a,kj+b) depends only on h(n,j),a,b. Visible output
is a letter-to-letter coding. Use n = word length and j = zero-based
distance from the RIGHT. At j<n output either the scanner state q alone
or (q,c), with c its OUTGOING bit in the zero column. At j>=n output A
or (A,0), including the entire row n=0. No extra boundary color is assumed.
The bounds concern this choice of origin, orientation and coding.

Equal hidden letters force equal visible letters after every common string
of paired base-k digits. At scale s=k**t we can thus compare tiles of side s
starting at (s*n,s*j). Include all known rows even in a partially observed
tile. The common observations are prefixes of signatures ordered by scale,
then row, then column. Two different prefix-maximal signatures disagree at
a known coordinate, so each requires its own hidden letter. This compares
positions at *different* depths as well as positions in the same row.

Every infinite branch passes through one of the genuine depth-25 nodes.
Take a minimum separately for each model, with no constraint on the seed
width. This gives necessary conditions only. It does not test a substitution
at unbounded depth or bound recurrences using other encodings.
"""
from SmallMachine1494Pairs import TABLE
from SmallMachine1494RecordTree import normalized, reachable

DEPTH = 25
EXPECTED = {2: (32, 40), 3: (26, 29)}
ERASE_BIT = bytes(q // 2 for q in range(256))


def triangle(w):
    """Invert the parent relation down to the root, retaining q and c."""
    rows = []
    while w:
        row, output = bytearray(), []
        c = 0
        for letter in w:
            q = 'ABC'.index(letter)
            r, c = TABLE[q][c]
            row.append(2*q+c)
            output.append('ABC'[r])
        rows.append(bytes(reversed(row)))
        if len(w) == 1:
            assert w == 'B'
            break
        assert output[0] == 'A'
        w = ''.join(output[1:])
    return [b''] + rows[::-1]


def signatures(rows, k):
    """Ordered visible observations at all occupied and boundary positions."""
    depth = len(rows)-1
    for n in range(depth+1):
        # Include (0,1) for the strictly exterior positions j>n. They all
        # have blank descendants. The diagonal j=n can have interior ones.
        for j in range(n+1 if n else 2):
            key = bytearray()
            s = 1
            # Larger scales could only compare n=0 positions, which are
            # already distinguished by the visible B at (1,0).
            while s <= depth and s*n <= depth:
                start = s*j
                for r in range(s*n, min(len(rows), s*(n+1))):
                    key.extend(rows[r][start:start+s].ljust(s, b'\0'))
                s *= k
            yield bytes(key)


def maximal_count(keys):
    # The extensions of each prefix form an interval in lexicographic order.
    ordered = sorted(set(keys))
    return len(ordered) - sum(b.startswith(a) for a, b in zip(ordered, ordered[1:]))


def counts(rows, k):
    paired = set(signatures(rows, k))
    plain = {key.translate(ERASE_BIT) for key in paired}
    return maximal_count(plain), maximal_count(paired)


def main():
    words = reachable(DEPTH)
    nodes = sorted(w for w in words if normalized(w))
    print(f'Depth {DEPTH}: {len(words)} reachable words, {len(nodes)} nodes')
    if (len(words), len(nodes)) != (502391, 587):
        raise ValueError('unexpected depth-25 census')
    triangles = [triangle(w) for w in nodes]
    for k, expected in EXPECTED.items():
        scores = [counts(t, k) for t in triangles]
        for i, name in enumerate(('q', '(q,c)')):
            minimum, witness = min((s[i], w) for s, w in zip(scores, nodes))
            print(f'k={k}, {name}: at least {minimum} letters '
                  f'(a minimizing prefix ends at {witness})')
            if minimum != expected[i]:
                raise ValueError('unexpected lower bound')


if __name__ == '__main__':
    main()
