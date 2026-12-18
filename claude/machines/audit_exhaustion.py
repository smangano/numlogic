"""Check the exhaustion images and parity languages. Run from the repository root."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from audit_alternative import ROOT, require, LEAN

MODULES = ["BooleanExhaustionWords", "SmallMachineUImageWords"]
NAMES = ["BooleanMachine.exhaustion_values", "BooleanMachine.exhaustion_words"]
NAMES += ["SmallMachineU.Image." + name for name in
          "upper lower_packed lower_short lower exact_image complete forced free packed_full packed_drop packed_converges".split()]


def audit(directory):
    env = dict(os.environ, LEAN_PATH=str(directory))
    built = set()

    def build(name):
        if name == "Std" or name in built:
            return
        source = LEAN / (name + ".lean")
        for dep in re.findall(r"^import\s+(\w+)", source.read_text(), re.M):
            build(dep)
        print("Building", name, flush=True)
        subprocess.run(["lean", "-o", directory/(name+".olean"), source.name],
                       cwd=LEAN, env=env, check=True)
        built.add(name)

    for m in MODULES:
        build(m)
    query = "".join(f"import {m}\n" for m in MODULES)
    query += "".join(f"#print axioms {name}\n" for name in NAMES)
    result = subprocess.run(["lean", "--stdin"], input=query, text=True, cwd=ROOT,
                            stdout=subprocess.PIPE, env=env, check=True)
    lines = result.stdout.splitlines()
    require(len(lines) == len(NAMES), result.stdout)
    for name, line in zip(NAMES, lines):
        prefix = f"'{name}' depends on axioms: ["
        require(line == f"'{name}' does not depend on any axioms" or
                (line.startswith(prefix) and line.endswith("]") and
                 set(line[len(prefix):-1].split(", ")) <=
                 {"propext", "Classical.choice", "Quot.sound"}), line)
    print(len(built), "modules built,", len(NAMES), "declarations passed the axiom check.")


def gray_step(x):
    return (x >> 1) ^ (x if x & 1 else 0)


def spread(x):
    return sum(((x >> j) & 1) << (2*j) for j in range(x.bit_length()))


def u_step(x):
    # Literal five-state scan on an odd input. A one resets the carry to 2.
    if x % 2 == 0:
        return x // 2
    y, carry = 0, 2
    for j in range(x.bit_length()+1):
        b = (x >> (j+1)) & 1
        y |= ((b+carry) & 1) << j
        carry = 2 if b else max(0, carry-1)
    return y


def check_images(last=5):
    seen = {s: set() for s in range(1, last+1)}
    # Every shape at count s occurs by width 4s-3.
    for seed in range(1, 1 << (4*last-3)):
        x, s = seed, 0
        for _ in range(x.bit_length()):
            s += x % 2
            x = u_step(x)
        if s <= last:
            seen[s].add(x)
    for s in seen:
        expected = {2*spread(z) for z in range(1 << (s-1), 1 << s)
                    if bin(z).count("1") % 2}
        require(seen[s] == expected, (s, seen[s] ^ expected))
        print("U odd count", s, "exhaustion states", sorted(expected))


def check_words(h=6):
    s = h+2

    def words(states, step):
        result = set()
        for x in states:
            word = ""
            for _ in range(h):
                word += str(x % 2)
                x = step(x)
            result.add(word)
        return result

    t = words((x for x in range(3**s//2+1, 3**s) if x%3),
              lambda x: (3*x+1)//2 if x%2 else x//2)
    states = [x for x in range(1 << (s-1), 1 << s) if bin(x).count("1") % 2]
    g = words(states, gray_step)
    u = words((2*spread(x) for x in states), u_step)
    require(len(t) == len(g) == 2**h, (len(t), len(g)))
    require(u == {w for w in t if "1" not in w[::2]}, u)
    print("Words of length", h, "at odd count", s, "for T, U, G:", len(t), len(u), len(g))
    for length in range(2*s+1):
        def traces(x, step):
            word = 0
            for _ in range(length):
                word = 2*word + x%2
                x = step(x)
            return word

        gray_count = len({traces(x, gray_step) for x in states})
        u_count = len({traces(2*spread(x), u_step) for x in states})
        require(gray_count == 2**min(length, s-2), (length, gray_count))
        require(u_count == 2**min(length//2, s-2), (length, u_count))

    path = [24769]
    for _ in range(29):
        path.append(gray_step(path[-1]))
    require(sum(x % 2 for x in path[:15]) == 8, path)
    require(path[15:22] == [193, 161, 241, 137, 205, 171, 254], path)
    require(path.index(1) == 29, path)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        audit(Path(tmp))
    check_images()
    check_words()
