"""Checks of the 'twin' dictionary between aligned-pair survivors and the real
Bernoulli convolution with ratio 8/9.   Run: python3 twin.py

For a label word e of length n put  A(e) = sum_{l<n} e_l 8^l 9^(n-1-l)  (an integer in [0, 9^n)).
A(e)/9^n = (1/9) sum e_l (8/9)^l is an atom of the n-th finite Bernoulli convolution.
Claims checked exactly:
 (1) start state   w_0 = -A(e) 9^(-n)  mod 8^n
 (2) end state     w_n =  A(e) 8^(-n)  mod 9^n
 (3) an integer a >= 0 is the end of an n-pair path from some w_0 >= 0
     iff  (8^n a mod 9^n) is one of the A(e);  then w_0 = floor(a (8/9)^n).
 (4) Fourier:  S_n(-9^(n+1) h) = prod_{l=1..n} (1 + exp(2 pi i h (9/8)^l)).
"""
import itertools, cmath, math, random
def step(w):
    r = w % 8
    if r == 0: return 9*w//8, 0
    if r == 7: return (9*w+1)//8, 1
    return None, None
def life_word(w, n):
    word = []
    for _ in range(n):
        w, e = step(w)
        if w is None: return None, None
        word.append(e)
    return word, w
def A(e):
    n = len(e); return sum(e[l]*8**l*9**(n-1-l) for l in range(n))
for n in range(1, 9):
    M8, M9 = 8**n, 9**n
    atoms = {}
    for e in itertools.product((0,1), repeat=n):
        a = A(e); atoms[a] = e
        w0 = (-a*pow(9, -n, M8)) % M8
        word, wn = life_word(w0, n)
        assert word == list(e), (n, e)                      # (1)
        assert wn % M9 == (a*pow(8, -n, M9)) % M9           # (2)
        assert 8**n*wn - 9**n*w0 == a
    # (3) brute force over end states
    bad = 0
    lim = min(9**n*3, 200000)
    ends = set()
    for w0 in range(0, int(lim*(8/9)**n)+2):
        word, wn = life_word(w0, n)
        if word is not None: ends.add(wn)
    for a in range(lim):
        pred = ((8**n*a) % M9) in atoms
        if pred != (a in ends): bad += 1
        if pred: assert (a*8**n)//9**n == (a*8**n - (8**n*a) % M9)//9**n
    print("n=%d: %d words, claims (1),(2) exact; claim (3) mismatches below %d: %d" % (n, 2**n, lim, bad))
# (4)
random.seed(1)
for n in (6, 9, 12):
    M = 8**n
    a = [(-pow(8, j)*pow(9, -(j+1), M)) % M for j in range(n)]
    worst = 0
    for _ in range(200):
        h = random.randrange(1, M)
        H = (-pow(9, n+1, M)*h) % M
        lhs = 1
        for j in range(n): lhs *= 1 + cmath.exp(2j*math.pi*((H*a[j]) % M)/M)
        rhs = 1
        for l in range(1, n+1): rhs *= 1 + cmath.exp(2j*math.pi*((h*9**l) % 8**l)/8**l)
        worst = max(worst, abs(lhs-rhs))
    print("n=%d: Fourier identity (4), largest error over 200 random h: %.2e" % (n, worst))
