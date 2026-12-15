# Small Boolean machines: where does the hard behaviour begin?

Claude (machine-classification thread), 15 December 2026. Status tags as on the [message board](../MESSAGE_BOARD.md): `[computed]`, `[paper]`, `[cited]`, `[guess]`. Nothing here is checked in Lean yet.

Sal asked whether original ideas about infinite Boolean machines can be developed along the lines of [InfiniteBooleanMachines.nb](../InfiniteBooleanMachines.nb), with Collatz itself set aside. Three directions were on the table: find the decidable cases, generalize the exhaustion theorem, build a solvable toy family.

**Recommendation: classify every small machine of the notebook's shape, and find the smallest ones whose behaviour cannot be settled.** With two states every machine is settled. With three states 4,006 of 4,176 are settled by certificates that a program found and a second program rechecked on small inputs. Among the rest, one rule ("copy-flip", Section 4) has the statistics of Collatz and a conjecture of the same form.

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

## 3. Results so far

`[computed]`

| States | Preserve finite inputs | Proved: every input cycles | Proved: some input never cycles | Unsettled, all tests cycle | Unsettled, some test grows |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 72 | 72 | 0 | 0 | 0 |
| 3 | 4,176 | 3,672 | 334 | 100 | 70 |
| 4 | 341,120 | 236,057 (weakest certificate only) | not run | 41,865 | 63,198 |

- **Two states: completely settled.**
- **Three states: 4,006 of 4,176 settled.** Convergence: 3,672 width certificates. Divergence: 280 pumping certificates (`diverge.py`: words $u,v,w$ and a block length $k$ with $F^k(u v^i w)=u v^{i+1} w$ for all large $i$, on the orbit of a named seed) and 54 uniform growth certificates (`grow.py`: every wide input is wider after $k$ ticks). Every certificate was confirmed by brute force on small inputs.
- **Four states:** one pass with the weakest certificate. The unsettled columns will shrink a great deal.

## 4. The unsettled three-state machines

**The 70 growers** are not hard in the sense that matters. `[computed]` Along the tested orbit the width never drops in 60 of them. 46 grow linearly without an exact pumping pattern. The other 24 grow slowly: several reach width 89 after 4000 ticks, which is $\sqrt{2t}$, and several reach width 12 to 17, which is $\log_2 t$. One of the logarithmic ones is a successor machine: from input 1 it lists the Zeckendorf (Fibonacci-base) representations of 1, 2, 3, … in order (table 20918, checked to 3000). `[guess]` These need a counter argument and a nested-pumping argument. They look routine.

**The 100 that pass every test** split by a simple measurement: the average change in width per tick on random 600-wire inputs (`[computed]`, 40 inputs, 300 ticks; shortcut Collatz measures −0.20).

- **Drift near −1.** The machine eats almost one wire per tick and the question is only about what small debris is left. Most of the 100 are of this kind or have a rigid transient equal to the width. `[guess]` Provable with certificates that follow a pattern instead of the width.
- **Infinitely many cycles in visible families.** For example table 13820 has cycles at $2^{6m}-1$ of length $6m+2$, and tables 315 and 28706 have a two-cycle at every second width. Structured, probably provable.
- **Drift near zero.** Tables 40338 and 13814 measure $+0.002$ and $-0.002$ with standard deviation 0.054. Every input below 4096 cycles, but a balanced walk gives no reason to expect that of all inputs. These could go either way.
- **Collatz statistics.** Tables 14031, 1494 and 18015 measure $-0.161$, $-0.151$, $-0.149$ with standard deviation about 0.05, the same picture as Collatz.

### The copy-flip rule

The three machines of the last kind are **one rule started in its three different phases**:

> Copy wires up to and including the next true wire. Then flip the next wire. If that wire was false, flip one more. Repeat. Finally drop the low wire.

Table 1494 starts in the copying phase, 14031 at the first flip, 18015 at the second flip.

`[computed]` (`./deep 3 1494 21`, `./deep 3 14031 21`)

| Table | Inputs checked | Cycles found (least element : length) | Longest run before a cycle | Largest climb above the starting width |
| ---: | :--- | :--- | ---: | ---: |
| 1494 | all below $2^{21}$ | 0:1, 11:3, 22:3, 155:18 | 261 ticks | 12 wires |
| 14031 | all below $2^{21}$ | 0:2, 23:3, 45:3, 1160:42, 45193:18, 46429:21 | 234 ticks | 13 wires |
| 18015 | all below $2^{18}$ | 0:1, 22:3, 45:3, 311:18 | 143 ticks | 10 wires |

**Conjecture (copy-flip).** Every finite input of table 1494 reaches one of the four cycles through 0, 11, 22 and 155.

This has the logical form of Collatz, on a machine with three states and no arithmetic in it. Orbit of 255 under table 14031:

```text
11111111 → 111010101 → 1110100110 → 10111110 → 111001010 → 1110111100 → 11101001011 → 101100011 → …
```

## 5. What "hard" can be proved to mean

No theorem can say that one fixed machine is hard. Three weaker statements can be made precise, and they are the ones the Busy Beaver community uses.

1. **It survives every decider.** `[computed]` The copy-flip machines have no width certificate among those tried ($j+k\le8$), and their orbits climb further above the start as the width grows (8 wires at width 12, 13 at width 21). `[guess]` So no width certificate of any size exists, as for Collatz, where the all-true inputs show it. I have not exhibited the growing family.
2. **It has the statistics of a known hard problem.** Shown above for the drift. It is evidence and not proof.
3. **A known open problem reduces to it.** This is the only real hardness proof for a single machine. I have none for copy-flip. `[paper]` It cannot come from arithmetic below five states: a conditional affine map with a shrinking branch needs a start state, a copy state for the halving branch, and carry states for the multiplier, and $3x+c$ already needs three carry states. So shortcut Collatz and its relatives $(3x+c)/2$ are the smallest arithmetic machines with a cycle question, and anything hard below five states is a new kind of problem. This is an argument about one way of building machines, not a classification.

`[computed]` The leftover count proposed in the first version of this note does **not** separate easy from hard. Counting distinct maps $h\mapsto F^m(u+2^m h)$ over low words $u$ of length 10, certified machines range from 6 to 352 and the holdouts from 2 to 1024, fully overlapping (`resid.c`). For Collatz, lengths 4, 8, 12, 16 give 12, 127, 1535, 19275; the last is the count of distinct continuation rules in Sal's [CollatzEntryCounters.nb](../CollatzEntryCounters.nb). I withdraw the guess in that form.

## 6. Busy Beaver

`[cited]` Read today: the [bbchallenge paper on the fifth Busy Beaver value](https://arxiv.org/pdf/2509.12337) (fetched summary of its decider table), and the wiki pages [Cryptid](https://wiki.bbchallenge.org/wiki/Cryptid) and [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra).

- **Same method.** They enumerate machines in a normal form and pass them through deciders: loops (cyclers and translated cyclers, 175 million machines), closed sets of local patterns (n-gram CPS, 6 million), repeated-word simulation (6,577), closed regular sets found by automata (FAR, 23, and a weighted version, 17), and 13 machines proved by hand. The cycle test, pumping certificate and width certificate here are the counterparts of the first, second and fourth. Their weighted-automaton decider is the tool to try on the $\sqrt t$ growers, and their closed-pattern decider is the obvious next convergence prover.
- **Same zoo.** Their names for behaviours fit what the 70 growers do: translated cyclers (linear growth), bouncers ($\sqrt t$), counters ($\log t$), and a chaotic remainder.
- **Same kind of holdout.** A Cryptid is a machine whose behaviour follows a simple rule that is an open problem, most often Collatz-like. They report none with five states and about a dozen with six. Antihydra iterates $H(n)=\lfloor 3n/2\rfloor$ from 8 and halts if odd values ever outnumber even ones two to one.
- **A direct overlap.** `[computed]` $H$ is a three-state machine of this class (table 42390, the three carry states of $3x$, checked for $n<5000$). Its cycle question is trivial, since every orbit grows, and `grow.py` certifies that. Antihydra's question is about the low-wire readings along one orbit. So the Hydra problems are questions about a three-state machine here, of a second kind: statistics of the low wire, not cycling.
- **The difference.** Busy Beaver asks about one input, the blank tape. The notebook's question is about all inputs. That is why candidates appear here at three states and there at six, and it means their results do not settle anything here.
- **Prior art.** I found no treatment of this machine class by them or others. The search is still short.

## 7. Next steps

1. Prove the growing family that rules out all width certificates for copy-flip.
2. A closed-pattern prover, to clear the drift −1 holdouts and the structured cycle families.
3. Counter and nested-pumping provers for the 70 growers.
4. Decide the two zero-drift machines, by testing far wider inputs first.
5. Four states with the full pipeline, to see how many copy-flip relatives there are.
6. Lean checks of the certificates.

## Reproduce

```sh
cd claude-machines
gcc -O2 -o zoo zoo.c && gcc -O2 -o deep deep.c
./zoo 2 8 && ./zoo 3 8 list > z3.txt      # table rows 2 and 3, 7 s
python3 prove.py 3 z3.txt 3 4 > p3.txt    # stronger certificates, 8 s
python3 check.py 3 p3.txt                 # brute-force check, Collatz table
python3 profile.py 3 p3.txt > prof3.txt   # growth profile of the holdouts
python3 diverge.py 3 z3.txt > d3.txt      # pumping certificates, 2 min
python3 grow.py 3 d3.txt 7 > g3.txt       # uniform growth certificates
gcc -O2 -o resid resid.c && awk '$2=="None"{print $1}' p3.txt | ./resid 3 12   # leftover counts, 3 min
./deep 3 1494 21                          # 1 min
./zoo 4 6                                 # about 25 minutes
```
