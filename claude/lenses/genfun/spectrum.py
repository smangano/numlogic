#!/usr/bin/env python3
"""Fourier transform of the residues of odd integers that avoid 5 mod 8.

E_j is the set of residues y mod 2^j of odd 2-adic integers all of whose
odd-to-odd gaps a = v2(3y+1) are 1 or 2, as far as j bits decide.  It satisfies

    E_j = g_1(E_{j-1})  u  g_2(E_{j-2}),   g_a(z) = (2^a z - 1)/3,

so |E_j| is a Fibonacci number, and W_j(b) = sum_{y in E_j} e(b y / 2^j) obeys

    W_j(b) = e(-c / 2^j) * (W_{j-1}(c) + W_{j-2}(c)),   c = b / 3 mod 2^j.

Usage:  spectrum.py JMAX          full spectrum for j <= JMAX (memory 2^JMAX)
        spectrum.py --check J     compare with brute-force iteration, j <= J
"""
import sys
import numpy as np


def brute(j):
    """Odd residues mod 2^j whose gaps are 1 or 2 while the bits last."""
    out = []
    for y in range(1, 1 << j, 2):
        z, bits, ok = y, j, True
        while bits > 0:
            # z is known mod 2^bits and is odd
            if bits == 1:
                break                      # gap undetermined: 1 is allowed
            if z % 4 == 3:
                a = 1
            elif bits == 2 or z % 8 == 1:  # 1 mod 4 with gap 2 possible
                a = 2
            else:
                ok = False
                break
            z = ((3 * z + 1) >> a) % (1 << max(bits - a, 0)) if bits > a else 0
            bits -= a
        if ok:
            out.append(y)
    return out


def levels(jmax):
    """Yield (j, W_j) with W_j an array over b mod 2^j."""
    prev2 = np.zeros(1, dtype=np.complex128)        # W_{-1} = 0
    prev1 = np.ones(1, dtype=np.complex128)         # W_0 = 1
    for j in range(1, jmax + 1):
        n = 1 << j
        inv3 = pow(3, -1, n) if j > 0 else 0
        b = np.arange(n, dtype=np.int64)
        c = (b * inv3) & (n - 1)
        w = prev1[c & (len(prev1) - 1)] + prev2[c & (len(prev2) - 1)]
        w = w * np.exp(-2j * np.pi * (c / n))
        yield j, w
        prev2, prev1 = prev1, w


def main():
    if sys.argv[1] == "--check":
        J = int(sys.argv[2])
        for j, w in levels(J):
            E = np.array(brute(j), dtype=np.int64)
            n = 1 << j
            direct = np.array([np.exp(2j * np.pi * ((b * E) % n) / n).sum()
                               for b in range(n)])
            print(j, len(E), "max diff", float(np.abs(direct - w).max()))
        return
    J = int(sys.argv[1])
    print("j |E_j| sup_odd arg_sup rms_odd  -log2(sup_odd)/j")
    for j, w in levels(J):
        if j < 3:
            continue
        size = w[0].real
        a = np.abs(w) / size
        odd = a[1::2]
        k = int(odd.argmax())
        rms = float(np.sqrt((odd ** 2).mean()))
        print(j, int(round(size)), f"{odd[k]:.6f}", 2 * k + 1,
              f"{rms:.3e}", f"{-np.log2(odd[k]) / j:.4f}", flush=True)


if __name__ == "__main__":
    main()
