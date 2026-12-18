#!/usr/bin/env python3
"""Is there a parity bias on the wires right after a finite input runs out?

For each width B this takes every x below 2^B, runs B ticks (so every input
wire has been read) and prints the fraction of inputs whose low wire is true
at ticks B, B+1, ..., B+5. A persistent departure from one half would be a
handle on the regeneration of lit low wires. The departure fades like
2^(-B/2).

Usage: exhaustion_bias.py B_max      (B_max = 20 takes about a minute)
"""
import sys


def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def main():
    max_b = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print(" B  share of inputs with a true low wire at ticks B .. B+5")
    for b in range(1, max_b + 1):
        count = [0] * 6
        for x in range(1 << b):
            y = x
            for _ in range(b):
                y = T(y)
            for k in range(6):
                count[k] += y & 1
                y = T(y)
        print(f"{b:2d}  " + " ".join(f"{c / (1 << b):.5f}" for c in count))


if __name__ == "__main__":
    main()
