"""In base 6 the shortcut Collatz map is a radius-1 cellular automaton: no carry chains.

Digits d_i (least significant first), d_i = 2*a_i + b_i with a_i in {0,1,2}, b_i in {0,1}.
  even n:  (n/2)_i        = a_i + 3*b_{i+1}
  odd  n:  (3n)_i         = 3*b_i + a_{i-1}      (a_{-1} = 0),  then +1 only touches digit 0 (3 -> 4),
           ((3n+1)/2)_i   = halving rule applied to those digits.
"""
def digits(n):
    out = []
    while n:
        out.append(n % 6); n //= 6
    return out or [0]

def value(ds):
    return sum(d * 6 ** i for i, d in enumerate(ds))

def half(ds):
    ds = ds + [0]
    return [ds[i] // 2 + 3 * (ds[i + 1] % 2) for i in range(len(ds) - 1)]

def triple_plus_one(ds):
    ds = ds + [0]
    out = [3 * (ds[i] % 2) + (ds[i - 1] // 2 if i else 0) for i in range(len(ds))]
    assert out[0] == 3
    out[0] = 4
    return out

def T_local(ds):
    return half(ds) if ds[0] % 2 == 0 else half(triple_plus_one(ds))

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

bad = 0
for n in range(1, 300000):
    if value(T_local(digits(n))) != T(n):
        bad += 1
print("base-6 local rule vs arithmetic, n < 300000: mismatches =", bad)
