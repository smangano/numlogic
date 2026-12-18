"""Certify a surplus of one odd tick per nine pairs in the read window.

Run with python3 -B claude/machines/switch_gain.py. No dependencies.

Let T be shortcut Collatz. For every x >= 0 and positive odd d we can
choose nine base-four digits of A, each 0 or 1, so that T starting at
x + 2*d*A sees at least ten odd inputs among its first eighteen ticks.

Why a finite check suffices

* If z encounters s odd inputs in its first 2n ticks, z + 4**n * b
  has the same input parities there and exits at T**(2n)(z) + 3**s * b.
  Each step divides the difference by two and each odd step also
  multiplies it by three. Thus for n pairs we need x modulo 4**n and
  d modulo 4**n / 2. We start from all four x and the one odd d at n=1.
* Call a residue pair successful if some A gives more than n odd ticks.
  Success persists at all lifts. Keep the n digits. The choices 0,1
  for digit n change the input after 2n ticks by 2*d*3**s. This is 2
  modulo 4, so the second tick of the new pair can always be made odd.
  We therefore lift only failures, testing all 16 children of each.
  No failures remain at n=9. The witness at n=8 shows that nine is
  minimal for this uniform statement about arbitrary x and odd d.
* To concatenate, write A + 4**9 * B. The residual problem starts
  at x' = T**18(x + 2*d*A) with d' = d*3**s, still odd, and input
  x' + 2*d'*B. Iterate on B. At the end each leftover pair can add
  at least one odd tick by the same digit choice as in the lifting step.

Start from x=0, d=1. At width k=2r+1, write the resulting r digits of
X low to high in r all-even pairs from zero, reaching 2X. Then use
control 1 for the next r pairs. These 2r read ticks agree in parity
with ordinary T because the switch adds multiples of 2**(k-1) before
wrapping modulo 2**k. See SmallMachinePlace.write_digits and
SmallMachineProgram.actual_bit. The read window contains at least
r + floor(r/9) odd ticks, a fraction at least 5/9 when 9 divides r.

For any message of length m take r=19m. In each block of 19 pairs use
the first digit to prescribe its second input parity. As above the two
choices differ by 2 modulo 4, so exactly one works. Use the next nine
digits for a gain of at least one, then the final nine for another.
In every block, even if the data pair contributes no odds, we have at
least 20 odds in 38 ticks. Read ticks 38*j+1 (zero based) carry the
message. Different messages give distinct seeds 2X and parity words.

The initial write costs r units of weight. The first read tick is
even, so the two phases together have strictly negative weight for
r > 0. The construction gives no closed walk or infinite integer orbit.
"""


def shortcut(x):
    return (3*x + 1)//2 if x % 2 else x//2


def run(x, ticks):
    """Return the exit and the count of odd inputs, excluding the exit."""
    count = 0
    for _ in range(ticks):
        count += x % 2
        x = shortcut(x)
    return x, count


def certify():
    """Test every binary choice of the n digits on each remaining class."""
    candidates = [(x, 1) for x in range(4)]
    words = [0]
    expected = (2, 16, 96, 376, 744, 736, 224, 8, 0)
    print("pairs  classes tested  failures")
    for n, remaining in enumerate(expected, 1):
        modulus = 4**n
        words = words + [a + modulus//4 for a in words]
        scores = bytes(run(z, 2*n)[1] for z in range(modulus))
        failures = [(x, d) for x, d in candidates
                    if all(scores[(x + 2*d*a) % modulus] <= n for a in words)]
        print(f"{n:5}  {len(candidates):14}  {len(failures):8}")
        assert len(failures) == remaining
        if n == 8:
            assert (10068, 10923) in failures
            assert max(run(10068 + 2*10923*a, 16)[1] for a in words) == 8
        candidates = [(x + i*modulus, d + j*(modulus//2))
                      for x, d in failures for i in range(4) for j in range(4)]
    assert not candidates


def gain(x, d, n):
    """Choose one block independently of the certificate's score tables."""
    assert 1 <= n <= 9 and d % 2
    for mask in range(1 << n):
        a = sum(((mask >> j) & 1) * 4**j for j in range(n))
        y, s = run(x + 2*d*a, 2*n)
        if s >= n + n//9:
            return a, y, d * 3**s
    raise AssertionError((x, d, n))


def construct(r):
    x, d, X = 0, 1, 0
    for i in range(0, r, 9):
        a, x, d = gain(x, d, min(9, r-i))
        X += a * 4**i
    return X


def message_seed(word):
    """Return the base-four word X. The state at the start of reading is 2X."""
    x, d, X = 0, 1, 0
    for j, target in enumerate(word):
        assert target in "01"
        a = (shortcut(x) % 2) ^ int(target)
        z = x + 2*d*a
        assert shortcut(z) % 2 == int(target)
        x, s = run(z, 2)
        d *= 3**s
        X += a * 4**(19*j)
        for offset in (1, 10):
            a, x, d = gain(x, d, 9)
            X += a * 4**(19*j + offset)
    return X


def read_bits(X, r):
    """Simulate the two phases in the actual low graph and compare every bit."""
    Q = 2 * 4**r
    low = 0
    digits = [(X >> (2*i)) & 3 for i in range(r)]
    for a in digits:
        assert a in (0, 1) and low % 2 == 0
        mid = (shortcut(low) + a*(Q//2)) % Q
        assert mid % 2 == 0
        low = shortcut(mid) % Q
    assert low == 2*X
    plain = low
    bits = []
    for i in range(2*r):
        assert low % 2 == plain % 2
        bits.append(low % 2)
        low = (shortcut(low) + (1-i%2)*(Q//2)) % Q
        plain = shortcut(plain)
    return bits


def replay(r):
    bits = read_bits(construct(r), r)
    for i in range(0, 2*r, 18):
        block = bits[i:i+18]
        assert sum(block) >= len(block)//2 + len(block)//18
    assert sum(bits) >= r + r//9
    return sum(bits)


def replay_messages(m):
    """Check each 38-tick block, including the two nine-pair gain blocks."""
    seeds = set()
    for value in range(1 << m):
        word = format(value, f"0{m}b") if m else ""
        X = message_seed(word)
        bits = read_bits(X, 19*m)
        assert "".join(map(str, bits[1::38])) == word
        for i in range(0, 38*m, 38):
            assert sum(bits[i+2:i+20]) >= 10
            assert sum(bits[i+20:i+38]) >= 10
            assert sum(bits[i:i+38]) >= 20
        seeds.add(2*X)
    assert len(seeds) == 1 << m
    print(f"k={38*m+1}, message length {m}, distinct seeds {len(seeds)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active")
    certify()
    for r in list(range(1, 28)) + [90, 900]:
        count = replay(r)
        if r in (9, 18, 27, 90, 900):
            print(f"k={2*r+1}, {count}/{2*r} read ticks odd, weight {count-r:+d}")
    for m in range(6):
        replay_messages(m)
