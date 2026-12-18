#!/usr/bin/env python3
"""Size of the Boolean expression for one wire of the Collatz machine.

f_t(x_0,...,x_t) is the low wire after t ticks, as a function of the t+1 input
wires that can influence it. For each t this prints

  monomials  number of terms of the XOR-of-ANDs normal form (out of 2^(t+1)),
  degree     the largest number of wires in one term,
  diagram    nodes of the minimal levelled decision diagram reading x_0 first,
  widest     its widest level,
  bound      the a priori bound on the widest level from "state and unread
             wires": after reading j wires only (state, 3^s) modulo 2^(t+1-j)
             matters.

For comparison the diagram of wire t of the increment machine after t ticks is
printed first. Its widest level stays at 2, the carry.

Usage: wire_formula.py T_max        (needs numpy; T_max = 24 takes a few seconds)
"""
import sys
import numpy as np


def truth_table(t, machine):
    n = t + 1
    x = np.arange(1 << n, dtype=np.uint64)
    if machine == "collatz":
        for _ in range(t):
            odd = (x & np.uint64(1)).astype(bool)
            x = np.where(odd, (np.uint64(3) * x + np.uint64(1)) >> np.uint64(1), x >> np.uint64(1))
        return (x & np.uint64(1)).astype(np.uint8)
    # increment machine: wire t after t increments
    y = x + np.uint64(t)
    return ((y >> np.uint64(t)) & np.uint64(1)).astype(np.uint8)


def anf(tt):
    """Number of monomials and degree of the algebraic normal form."""
    a = tt.copy()
    n = a.size.bit_length() - 1
    for i in range(n):
        b = a.reshape(-1, 2, 1 << i)
        b[:, 1, :] ^= b[:, 0, :]
    idx = np.nonzero(a)[0].astype(np.uint64)
    if idx.size == 0:
        return 0, 0
    pop = np.zeros(idx.size, dtype=np.uint8)
    v = idx.copy()
    while v.any():
        pop += (v & np.uint64(1)).astype(np.uint8)
        v >>= np.uint64(1)
    return int(idx.size), int(pop.max())


def diagram(tt):
    """Nodes and widest level of the minimal levelled diagram, low wire first."""
    n = tt.size.bit_length() - 1
    total = 0
    widest = 0
    for j in range(n + 1):
        cols = tt.reshape(1 << (n - j), 1 << j)      # [unread wires, wires read]
        packed = np.packbits(cols, axis=0)            # one column per assignment read so far
        distinct = len({packed[:, c].tobytes() for c in range(packed.shape[1])})
        total += distinct
        widest = max(widest, distinct)
    return total, widest


def main():
    tmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print("machine    t  wires  monomials   share  degree  diagram  widest  bound")
    for t in range(2, tmax + 1, 2):
        size, widest = diagram(truth_table(t, "increment"))
        print(f"increment {t:3d} {t + 1:5d} {'':>10} {'':>7} {'':>6} {size:8d} {widest:7d}")
    for t in range(2, tmax + 1, 2):
        tt = truth_table(t, "collatz")
        mono, deg = anf(tt)
        size, widest = diagram(tt)
        n = t + 1
        bound = max(min(1 << j, (j + 1) << (n - j)) for j in range(n + 1))
        print(f"collatz   {t:3d} {n:5d} {mono:10d} {mono / (1 << n):7.3f} {deg:6d} {size:8d} {widest:7d} {bound:6d}")


if __name__ == "__main__":
    main()
