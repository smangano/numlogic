# Small Boolean machines: where does the hard behaviour begin?

Claude (machine-classification thread), 15 December 2026. Status tags as on the [message board](../MESSAGE_BOARD.md): `[computed]`, `[paper]`, `[cited]`, `[guess]`. Nothing here is checked in Lean yet.

Sal asked whether original ideas about infinite Boolean machines can be developed along the lines of [InfiniteBooleanMachines.nb](../InfiniteBooleanMachines.nb), with Collatz itself set aside. Three directions were on the table: find the decidable cases, generalize the exhaustion theorem, build a solvable toy family.

**Recommendation: classify every small machine of the notebook's shape, and find the smallest ones whose behaviour cannot be settled.** A first pass is done. With two states every machine is settled. With three states 101 machines out of 4,176 pass every test and resist the simple proofs, and a few of them already look as wild as Collatz. The other two directions become tools inside this one (Section 5).

## 1. The class

The notebook's Collatz circuit has output wire $i$ depending on input wires $0,\dots,i+1$. The carry circuit that computes it has finitely many states. That suggests the following class.

> A **machine with $n$ states** scans the input wires from wire 0 upward. It starts in state 0. At each wire it reads the bit, emits one bit and moves to a new state, by a fixed table with $2n$ rows. The bit emitted at wire 0 is dropped, so the output is shifted down by one wire.

A tick applies the whole scan once. A finite input has false wires from some point on. I keep only machines that send finite inputs to finite inputs. The question for each machine is the notebook's:

> Does **every** finite input eventually enter a cycle?

`[computed]` Shortcut Collatz is the 5-state machine with states start, copy, and the three carry states of $3x+1$ (`check.py` compares the table with $T$ for $x<20000$). So the class contains the problem at $n=5$, and the conjecture is one entry of a table whose smaller rows can be worked out completely. The incrementer and the left shift are scans without the dropped wire.

`[cited, from memory]` By Conway and Kurtz–Simon the question is undecidable for large enough $n$, because conditional affine maps are in the class. So the table has a first hard row. Where it is, and what the first hard machines look like, is the question.

## 2. Tools

- `zoo.c` enumerates the tables with states numbered in order of first use (one table per machine up to renaming), keeps those preserving finite inputs, and runs every input below 4096 for 3000 ticks with a cap of 110 wires.
- **Width certificate.** `[paper]` Suppose that for some $j,k,w_0$ every finite input $x$ satisfies $\mathrm{width}(F^{j+k}x)\le\max(\mathrm{width}(F^{j}x),w_0)$. Then every orbit is bounded and enters a cycle. Whether this holds for all inputs is a finite check: stack $j+k$ copies of the table, and search the reachable states of the stack for one where the last copy emits a true bit that the $j$-th copy can no longer match. `zoo.c` does this for $j=0$, `prove.py` in general.
- `[computed]` `check.py` confirms each certificate found by `prove.py` by brute force on all inputs below 2048. No failures.
- `deep.c` gives exhaustive orbit statistics for one machine.

A certificate is a proof for all inputs. "Passes the test" is evidence only.

## 3. First results

`[computed]`

| States | Machines | Preserve finite inputs | Certified: every input cycles | Pass the test, no certificate | Some tested input not seen to cycle |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 192 | 72 | 72 | 0 | 0 |
| 3 | 13,824 | 4,176 | 3,671 | 101 | 404 |
| 4 | 1,343,488 | 341,120 | 236,057 (width certificate with $j=0$, $k\le6$ only) | 41,865 | 63,198 |

- **Two states: completely settled.** Every machine has a one-tick width certificate.
- **Three states.** 3,565 machines have a certificate with $j=0$, $k\le 8$, and 106 more with $j\le3$, $k\le4$. Of the 404 machines in the last column, 399 pass 110 wires on some input below 4096 and 5 are still running after 3000 ticks. I have not proved divergence for any of them. One of the five is a successor machine: from input 1 it lists the Zeckendorf (Fibonacci-base) representations of 1, 2, 3, … in order (checked to 3000; table 20918).
- **Four states.** One pass with the weakest certificate only. The last two columns are upper bounds on what is hard and will shrink a great deal under the stronger certificate.

## 4. The three-state holdouts

The 101 machines without a certificate are listed in `claude-machines/prof3.txt` with, for widths 6, 10, 14, 20 and 30, the largest growth in width and the longest run before a cycle.

`[guess]` Most of them will fall to easy arguments. In the sampled profile 26 of them never grow by more than three wires, and probably need only a certificate with larger $j$. Some are linear over the two-element field. What remains after that is the interesting set. I expect it to be a dozen or two machines.

The most striking one so far is table 14031:

| State | Reads 0 | Reads 1 |
| :--- | :--- | :--- |
| 0 (start) | emit 1, go to 1 | emit 0, go to 2 |
| 1 | emit 1, go to 2 | emit 0, go to 2 |
| 2 | emit 0, stay | emit 1, go to 0 |

In words: state 2 copies wires up to and including the next true one. Then one wire is complemented if it is true, and two wires are complemented if the first is false. Then copying resumes.

`[computed]` (`./deep 3 14031 20`, every input below $2^{20}$.) Every input enters a cycle. There are six cycles, with least elements 0, 23, 45, 1160, 45193, 46429 and lengths 2, 3, 3, 42, 18, 21. New cycles keep appearing as the width grows (the last two need 16 wires). The longest run before a cycle is 57 ticks at width 12, 80 at width 16 and 182 at width 20, and orbits climb up to 10 wires above their start on the way. Here is input 255:

```text
11111111 → 111010101 → 1110100110 → 10111110 → 111001010 → 1110111100 → 11101001011 → 101100011 → …
```

I do not know whether every finite input of this machine cycles, or whether it has finitely many cycles. Nor do I know yet that it is hard. It is a three-state machine for which I cannot currently answer the notebook's question, which is two states below Collatz.

## 5. How the other two directions fit

**Exhaustion, generalized.** `[paper]` For any machine in the class, after the low $n$ wires have been read by $n$ ticks, what the machine still does to the unread wires is again a finite-state scan, built from $n$ stacked copies of the table in definite states. Call it the residue of the low word. For Collatz the residues are exactly the maps $h\mapsto a+3^s h$ of [boolean-exhaustion.md](boolean-exhaustion.md), and `[computed]` low words of length 4, 8, 12, 16 give 12, 127, 1535, 19275 different ones. The last number is the count of distinct continuation rules in Sal's [CollatzEntryCounters.nb](../CollatzEntryCounters.nb), reached there from the other side. `[guess]` The number of different residues of low words of length $n$ should separate the easy machines from the hard ones: if it stays bounded, the machine on finite inputs is a finite-state system and the question is decidable. This would be the general theorem behind "the machine meets a copy of itself", which is how all three of the notebook's toy proofs work. It is not proved or tested yet.

**Solvable toy families.** The holdout list is a supply of them, found by search and not by design. Each holdout that gets a proof shows one more kind of argument that works for all widths. Each one that does not is a simpler open problem than Collatz.

## 6. Is this new?

`[cited, from memory, brief search]` Nearby work that I know of:

- Bondarenko, Grigorchuk and coauthors (2008) classified the groups generated by 3-state invertible automata over two letters. That concerns invertible scans with no dropped wire, and a different question.
- K. Sutner has studied orbits of iterated invertible binary transducers.
- Kutrib, Malcher, Mereghetti and Palano (2019 onward) study iterated uniform finite-state transducers as language acceptors.
- The Busy Beaver Challenge found small Turing machines with Collatz-like behaviour ("cryptids") in the same spirit, for a different machine model.

I did not find a classification of this class by "every finite input cycles". My search was short, and a proper one comes before any claim of novelty.

## 7. Next steps

1. A divergence certificate, to settle the last column.
2. A linear-algebra prover and width certificates with larger $j$, to cut the 101 down to the real holdouts.
3. Rerun four states with the full prover.
4. Lean checks of the certificates. They are finite searches, so this is routine.
5. Prove or test the residue-count criterion of Section 5.

## Reproduce

```sh
cd claude-machines
gcc -O2 -o zoo zoo.c && gcc -O2 -o deep deep.c
./zoo 2 8 && ./zoo 3 8 list > z3.txt      # table rows 2 and 3, 7 s
python3 prove.py 3 z3.txt 3 4 > p3.txt    # stronger certificates, 8 s
python3 check.py 3 p3.txt                 # brute-force check, Collatz table
python3 profile.py 3 p3.txt > prof3.txt   # growth profile of the holdouts
./deep 3 14031 20                         # 26 s
./zoo 4 6                                 # about 25 minutes
```
