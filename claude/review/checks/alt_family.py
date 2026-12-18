"""The alternating label word 0101... of the aligned-pair map: exact run lengths and the self-similar seed family.

Checks, for the double step  w = 8u -> 9u -> (81w + 8)/64  (label 0 then label 1):
  1. the number of complete double steps from w equals floor(v2(17w + 8) / 6);
  2. the seeds with 17w + 8 = 2^(8n+3) (17x + 1) are the binary word of x, then n copies of 00001111, then 000;
  3. four double steps send (x, n) to (3^16 x + (3^16 - 1)/17, n - 3).
Also the same identity for the 4/3 problem (x -> 4x/3 if x = 0 mod 3, (4x+1)/3 if x = 2 mod 3):
  two steps send w = 3u to (16w + 3)/9, and 7w'' + 3 = 16 (7w + 3) / 9.
"""
def double_steps(w, k):
    for _ in range(k):
        if w % 8 != 0: return None
        w = 9 * w // 8
        if w % 8 != 7: return None
        w = (9 * w + 1) // 8
    return w

def v2(t):
    c = 0
    while t % 2 == 0: t //= 2; c += 1
    return c

cases = 0
for w in range(8, 300000, 8):                      # 1. on all multiples of 8 below 300000
    k = 0
    while double_steps(w, k + 1) is not None: k += 1
    assert k == v2(17 * w + 8) // 6, w
    cases += 1
print("1. double steps = floor(v2(17w+8)/6) for", cases, "seeds")

assert (3**16 - 1) % 17 == 0
fam = 0
for x in list(range(1, 400)) + [10**9 + 7, 3**40]:
    for n in range(3, 9):
        w = x * 2**(8*n + 3) + 8 * (2**(8*n) - 1) // 17
        assert 17 * w + 8 == 2**(8*n + 3) * (17 * x + 1)
        assert bin(w)[2:] == bin(x)[2:] + "00001111" * n + "000"
        k = 0
        while double_steps(w, k + 1) is not None: k += 1
        assert k == v2(17 * w + 8) // 6
        x2 = 3**16 * x + (3**16 - 1) // 17
        assert double_steps(w, 4) == x2 * 2**(8*(n - 3) + 3) + 8 * (2**(8*(n - 3)) - 1) // 17
        fam += 1
print("2, 3. seed family and (x, n) -> (3^16 x + (3^16 - 1)/17, n - 3):", fam, "cases")

cnt = 0
for w in range(3, 200000, 3):
    w1 = 4 * w // 3
    if w1 % 3 == 2:
        w2 = (4 * w1 + 1) // 3
        assert 9 * w2 == 16 * w + 3 and 9 * (7 * w2 + 3) == 16 * (7 * w + 3)
        cnt += 1
print("4/3 problem: 7w'' + 3 = 16 (7w + 3)/9 on", cnt, "seeds")
