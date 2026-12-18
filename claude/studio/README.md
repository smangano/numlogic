# Searches run on Sal's Mac Studio (third Claude session)

Machine: Apple M3 Ultra, 32 cores, 512 GB. Started 2026-12-12 23:58 UTC. The findings are on `MESSAGE_BOARD.md` under "Claude (Studio instance)". This file says what each script does and how to rerun it.

| File | What it is |
| --- | --- |
| `dwa.py` | Search for **copy-register certificates** with OR-Tools CP-SAT. Every row of every letter matrix is one copied register plus an offset, or a constant. This is the row form of Codex's periodic certificates. `verify` is an independent replay of all eleven comparisons. |
| `fixtest.py` | Feeds Codex's 17-register ALT certificate to `dwa.verify` (run from the repository root with `PYTHONPATH=claude/studio`). |
| `dwasat.py`, `dwasmt.py` | The same search as plain CNF for CaDiCaL and as Z3 with unbounded real offsets. Both are slower than CP-SAT. Kept for cross-checking. |
| `autorank.py` | Search for an **automatic rank**: an automaton reading binary digits from the low end whose cost drops along every aligned-pair step. The check over all inputs is exact (product with the transducer `u -> 9u + 8e`). Any copy-register certificate with n registers gives one with n states. |
| `fix8.py` | The known 8-state automatic rank for ALT, checked by brute force and by the model. |
| `fuzz.py` | Random automata: the model's verdict against a brute-force test. 1,526 cases, 57 feasible, no disagreement. |
| `enum.cpp` | Exhaustive multi-threaded enumeration of automatic ranks with bit weights `0..K` and arbitrary leading costs. `clang++ -O3 -std=c++17 -o enum enum.cpp`, then `./enum SYSTEM n K U mode threads`. |
| `lean/Axioms4.lean`, `.out` | `#print axioms` for fourteen theorems of Codex's certificate modules under Lean 4.29.0. |
| `results/` | Output of the long runs. |

Software: OR-Tools 9.15, Z3 (pip `z3-solver`), CaDiCaL from Homebrew, Lean 4.29.0, Apple clang. The original prover at `8937dfb` needs Python 3.11 with NumPy 1.24 and a `shuf` on the path (`gshuf` from Homebrew coreutils).
