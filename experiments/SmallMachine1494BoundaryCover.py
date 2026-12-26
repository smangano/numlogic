"""Reproduce the fixed and height-specific 1494 local invariant tests.

Pass the compiled SmallMachine1494BoundaryCover.cpp executable as argument.
Use --save DIR for the round counts and full synthetic witness words.
"""
import argparse
import subprocess
from pathlib import Path

from SmallMachine1494CutInvariant import problem, require


# Boundary, block bits, separate heights, final round, vertices, edges, result.
# A positive integer in the last field is the length of a rejected test's walk.
CASES = [
    ("D", 17, False, 67, 1178416, 3471341, 2208),
    ("D", 18, False, 53, 71004, 177191, "invariant"),
    ("D", 11, True, 64, 31667, 109879, 192),
    ("D", 12, True, 51, 0, 0, "empty"),
    ("B", 17, False, 55, 564607, 1641542, 960),
    ("B", 20, False, 73, 4536550, 13253886, 2400),
    ("B", 17, True, 75, 564999, 1652413, 576),
    ("B", 18, True, 81, 785042, 2229819, 72),
    ("B", 20, True, 96, 3410000, 9796529, 72),
]


def replay(word, trace, h):
    """Direct cyclic column update, using the six digits of machine 1494."""
    require(set(word) == {'0', '1'} and len(word) % len(trace) == 0, "invalid word")
    require(word[48:]+word[:48] != word, "not a witness")
    target = trace * (len(word)//len(trace))
    column = [(0, int(bit)) for bit in word]
    for i in range(h+1):
        require(column != target, f"actual violation at height {i}")
        if i == h:
            break
        inputs = [e ^ int(q != 0) for q, e in column]
        states = [(1494 // 6**(2*q + x) % 6) // 2
                  for (q, _), x in zip(column, inputs)]
        column = list(zip(states, inputs[1:]+inputs[:1]))
    return [2*q+e for q, e in column]


def run(binary, save, name, k, separate, h, vertices, edges, result):
    rows, trace = problem(name == 'B')
    cut = 48 if name == 'B' else 27
    seed = [str(len(rows))]
    for x, (q, e) in zip(rows, trace):
        block = (x >> cut) % (1 << k)
        require(e == ((block & 1) ^ int(q != 0)), "wrong emission")
        seed.append(f"{block} {q}")
    mode = 'layer' if separate else 'union'
    cmd = [binary, str(k), '120'] + (['--separate'] if separate else [])
    log = subprocess.check_output(cmd, input='\n'.join(seed)+'\n', text=True)
    if save:
        (save / f"{name}-{mode}-{k}.txt").write_text(log)
    lines = log.splitlines()
    require(len(lines) == h+2 and lines[-2] == f"{h} {vertices} {edges}", "counts changed")
    print(name, mode, k, h, vertices, edges, result, flush=True)
    if isinstance(result, int):
        tag, word = lines[-1].split()
        require(tag == 'splice' and len(word) == result, "unexpected walk")
        codes = replay(word, trace, h)
        if (name, k, separate) == ('B', 20, True):
            require(codes[::24] == [4, 1, 2], "unexpected replay")
            print("  72-tick witness:", word)
            print("  actual level-96 codes at 0,24,48:", codes[::24])
    else:
        require(lines[-1] == result, "missing certificate")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--save', type=Path)
    args = parser.parse_args()
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
    print("boundary mode k round vertices edges outcome/word-length")
    for case in CASES:
        run(args.binary.resolve(), args.save, *case)


if __name__ == '__main__':
    main()
