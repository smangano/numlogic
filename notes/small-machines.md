# Small Boolean machines: where does the hard behaviour begin?

Claude (machine-classification thread), 15 December 2026. Status tags as on the [message board](../MESSAGE_BOARD.md): `[computed]`, `[paper]`, `[cited]`, `[guess]`. Nothing here is checked in Lean yet.

Sal asked whether original ideas about infinite Boolean machines can be developed along the lines of [InfiniteBooleanMachines.nb](../notebooks/InfiniteBooleanMachines.nb), with Collatz itself set aside. Three directions were on the table: find the decidable cases, generalize the exhaustion theorem, build a solvable toy family.

**Recommendation: classify every small machine of the notebook's shape, and find the smallest ones whose behaviour cannot be settled.** With two states every machine is settled. With three states 4,006 of 4,176 are settled by certificates that a program found and a second program rechecked on small inputs. Among the rest, one rule ("copy-flip", Sections 4 and 4a) has the statistics of Collatz and the same kind of open question.

## 1. The class

The notebook's Collatz circuit has output wire $i$ depending on input wires $0,\dots,i+1$. The carry circuit that computes it has finitely many states. That suggests the following class.

> A **machine with $n$ states** scans the input wires from wire 0 upward. It starts in state 0. At each wire it reads the bit, emits one bit and moves to a new state, by a fixed table with $2n$ rows. The bit emitted at wire 0 is dropped, so the output is shifted down by one wire.

A tick applies the whole scan once. A finite input has false wires from some point on. I keep only machines that send finite inputs to finite inputs. The question for each machine is the notebook's:

> Does **every** finite input eventually enter a cycle?

`[computed]` Shortcut Collatz is the 5-state machine with states start, copy, and the three carry states of $3x+1$ (`check.py` compares the table with $T$ for $x<20000$). So the class contains the problem at $n=5$, and the conjecture is one entry of a table whose smaller rows can be worked out completely. The incrementer and the left shift are scans without the dropped wire.

`[paper]` The question is undecidable over the whole class, and $\Pi^0_2$-complete: see [small-machine-undecidable.md](small-machine-undecidable.md). (An earlier version cited Conway and Kurtz–Simon for this. Their maps divide by an arbitrary modulus and a scan can only halve, so the citation alone did not give it; the new note shows every generalized Collatz map is in the class after re-encoding.) So the table has a hard end. Where it is, and what the first hard machines look like, is the question.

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

**Corrected.** The first version of this note conjectured that table 1494 has exactly four cycles. That is false: it has many more, all too wide for the exhaustive search to see (Section 4a). What stays open is whether every finite input cycles.

## 4a. Copy-flip studied

Everything here is for table 1494 unless said otherwise. Scripts: `cycles.c`, `copyFlip` in [CollatzBinary.wl](../notebooks/CollatzBinary.wl).

**As Boolean expressions.** `[computed]` Let $p_i$ say that a flip is pending at wire $i$:

$$p_0=0,\qquad p_1=x_0,\qquad p_{i+1}=(x_i\wedge\neg p_i)\ \vee\ (\neg x_i\wedge x_{i-1}\wedge\neg p_{i-1}),\qquad y_i=x_{i+1}\oplus p_{i+1}.$$

So $y_0=x_1\oplus x_0$, $y_1=x_2\oplus x_1\oplus x_0$, and from $y_2$ on the formulas stop being linear. This is the same shape as the notebook's Collatz circuit, $y_i=x_{i+1}\oplus f_i(x_0,\dots,x_i)$, with a pending bit that looks two wires back in place of the three-valued carry. Checked against the table for all inputs below $2^{15}$. `CopyFlip.wl` gives the family as Mathematica expressions; it has not been run in Mathematica.

**It is a shift in disguise, exactly as Collatz is.** `[paper]` In every state the two input bits give different outputs, so the scan before the drop is a bijection of bit streams, and $x\mapsto(x_0,F(x))$ is a bijection. By induction the first $n$ low-wire readings along the orbit determine the low $n$ wires of $x$ and conversely. So every infinite sequence of readings occurs for exactly one stream, as Bernstein and Lagarias showed for Collatz, and $F$ preserves the fair-coin measure on streams. Moreover a stream with $F^k(x)=x$ is generated by a finite machine (the stack of $k$ tables plus $k$ wires of delay), so it is eventually periodic: each of the $2^k$ reading words of period $k$ gives one cycle point, and that point is an eventually periodic stream. It is a finite input when its tail is all false. This holds for every invertible table in the class.

**Width moves by $+1$ or $-2$, nothing else.** `[computed]` for all nonzero inputs below $2^{17}$; `[paper]` reason: one wire is dropped, and the top lit wire is either copied, after which two flips light two new wires, or flipped off, and then the wire below it is lit. So:

- every cycle other than 0 has period divisible by 3, and exactly a third of its ticks shrink;
- an orbit shrinks in the long run exactly when more than a third of its ticks flip the top wire. This is the counterpart of "more than $\log 2/\log 3$ of the ticks are even" for Collatz. The difference is where the deciding bit sits. In Collatz it is the low wire. Here it is the phase of the scan when it arrives at the top wire, which depends on every wire.

**Drift.** `[computed]` On random 6000-wire inputs over 6000 ticks the width changes by $-0.1515\pm0.004$ per tick for table 1494 and $-0.1453\pm0.003$ for 14031. So the top wire is flipped on about 38.4% of ticks. On a uniformly random input a single tick flips it with probability exactly $3/7$ (`[computed]` 56173 of 131071), which would give drift $-2/7$. Along an orbit the top wires are not independent of the scan phase, and the true rate is lower. I have no derivation of 0.384.

**All cycles of period up to 21.** `[computed]` Using the bijection, `cycles.c` computes the unique stream for each reading word of period $k$ and keeps those whose wires 256 to 511 are all false. Each one found was then confirmed by iterating $F$.

| Period | Cycles | Least elements |
| ---: | ---: | :--- |
| 1 | 1 | 0 |
| 3 | 2 | 11 and 22 |
| 12 | 14 | all between 39 and 137 wires wide |
| 18 | 2 | 155, and one 37 wires wide |
| 21 | 9 | all between 39 and 192 wires wide |
| all other periods up to 21 | 0 | |

For period 12 the count is still 14 when 2048 wires are computed. No cycle has a tail of true wires, so there is no counterpart of the negative Collatz cycles. Table 14031 has 23 cycles of period 12 and 15 of period 21 by the same computation.

**Extended on 24 December.** [1494-structure.md](1494-structure.md) carries this census to period 30 with a faster search (28 cycles of period 24, up to 354 wires wide, none of period 27 or 30, for widths below 4096) and collects the exact structure of the tick, a bound on the fastest climber and the reasons the structural attack did not close the table.

`[computed]` The big cycles do not attract typical inputs. Of 120 random inputs of 100 to 300 wires, all ended in the four small cycles (33 at 0, 66 and 7 at the two 3-cycles, 14 at the 18-cycle), after at most 4113 ticks.

**Climbing.** See Section 4b.

**Where this leaves the question.** Every finite input below $2^{21}$ cycles, and random wide inputs do too. Whether all do is open, and the machine has the three features that make Collatz resist: it is conjugate to the shift, its typical orbit shrinks by a drift argument that says nothing about exceptional orbits, and the quantity that decides shrinking is not a finite-state function of the low wires. Unlike Collatz it has many sporadic large cycles, which rules out any proof that would show "all orbits fall below a fixed bound".

## 4b. How far can an input climb?

Sal asked for a proof of the growing family that rules out all width certificates. **There is no such family of the simple kind I had assumed, and I could not prove that the climb is unbounded. What I can prove rules out every width certificate with $j+k\le31$, for inputs of every width.** Scripts: `excess.c`.

**What a climb rules out.** `[paper]` If the certificate $(j,k,w_0)$ of Section 2 holds, then an input of width at least $w_0$ never rises more than $j+k-1$ wires above its starting width: its width at tick $j$ is at most $j$ more, the widths at ticks $j, j+k, j+2k,\dots$ never increase, and between them it gains at most one wire per tick. So one input of width at least $w_0$ that climbs $c$ wires refutes every certificate with $j+k\le c$ and that $w_0$.

**Blocks.** `[paper]` Two false wires in a row put the scan in the copy state whatever came before. So lit stretches separated by at least two false wires do not influence each other during a tick. In particular, for a word $B$ with $h$ false wires below it,

$$F^t(B\cdot 2^h)=G^t(B)\cdot 2^{h-t}\qquad(t\le h),$$

where $G$ is the scan without the drop. The low lit wire of a block never moves under $G$, and $G$ is a permutation of the finite words (its inverse scan also preserves finite inputs). `[computed]` Checked for $B<2^{10}$, $h\le 40$ as part of the witness check below.

**A witness at every width.** `[computed]` $B=4496667$ (23 wires). $G^{190}(B)$ has 244 wires, which is $23+190+31$. So for every $h\ge190$ the input $B\cdot2^h$ climbs 31 wires above its own width, at tick 190. Checked directly with $F$ for $h=190, 200, 500$. With the first paragraph: **no width certificate with $j+k\le31$ exists, for any $w_0$.** A stack of 31 tables has $3^{31}$ states, so this also shows that the certificate search could never have succeeded in practice.

**No four growing ticks in a row.** `[paper]` For inputs of at least four wires, after a growing tick the top wires are `111`, the lowest of them read in the copy state. A second growing tick needs the copy state at that wire again and leaves `10111` (low wire first). A third needs the first of these five flipped, and leaves `0010111`. A fourth would need the copy state at the fifth of the seven wires, which requires the third to be flipped, which requires the second or the first to have been lit and copied. Both are false. `[computed]` The longest run is 3 for every nonzero input below $2^{26}$, including the shorter inputs.

**Correction, 25 December.** Each complete group of four ticks gains at most one wire, but up to three extra ticks can all grow. For $t=4q+r$ with $0\le r<4$, a climb of $c$ wires satisfies $c\le q+r$, hence $t\ge4c-9$. The previous $4c-2$ fails on $2\to7\to14\to29$, which gains three wires in three ticks. There is a [stronger restriction at a new maximum](1494-arrivals.md#what-the-history-forces).

**Why there is no simple family.** `[computed]`

- No block below $2^{18}$ has a width that grows by a fixed amount every $p$ ticks, for any $p\le60$, over ticks 200 to 400.
- The best climbers are not special in the long run. $B=4496667$ is 23 wires above the break-even line at tick 200 and 200 below it at tick 1600. Every block I followed ends up losing about 0.15 wires per tick, the same drift as random inputs.
- The largest climb found grows with the size of the block searched: 16, 20, 22, 24, 25, 31 for blocks of 14, 15, 18, 20, 21, 23 wires. This is what rare runs of luck in a random walk with negative drift look like.
- The wires below a point reach the wires above it only through the scan state at that point, once per tick. A body of $m$ wires can deliver only 137 different state sequences at $m=12$ out of $3^{12}$, growing by a factor near 1.47 per wire. So the top cannot be steered freely by choosing the wires below, which is how long growth is forced in Collatz (by choosing the parity sequence).

**Status.** That the climb is unbounded is `[guess]`, supported by the growth of the records. A proof would have to produce rare events of a deterministic system without a handle like the parity sequence, and I do not have one. The same missing handle is what a proof of "every input cycles" would need in the other direction.

## 5. What "hard" can be proved to mean

No theorem can say that one fixed machine is hard. Three weaker statements can be made precise, and they are the ones the Busy Beaver community uses.

1. **It survives every decider.** `[paper]` `[computed]` Copy-flip has no width certificate with $j+k\le31$ (Section 4b). `[guess]` None of any size, as for Collatz, where the all-true inputs show it.
2. **It has the statistics of a known hard problem.** Shown above for the drift. It is evidence and not proof.
3. **A known open problem reduces to it.** This is the only real hardness proof for a single machine. I have none for copy-flip. `[paper]` It cannot come from arithmetic below five states: a conditional affine map with a shrinking branch needs a start state, a copy state for the halving branch, and carry states for the multiplier, and $3x+c$ already needs three carry states. So shortcut Collatz and its relatives $(3x+c)/2$ are the smallest arithmetic machines with a cycle question, and anything hard below five states is a new kind of problem. This is an argument about one way of building machines, not a classification.

`[computed]` The leftover count proposed in the first version of this note does **not** separate easy from hard. Counting distinct maps $h\mapsto F^m(u+2^m h)$ over low words $u$ of length 10, certified machines range from 6 to 352 and the holdouts from 2 to 1024, fully overlapping (`resid.c`). For Collatz, lengths 4, 8, 12, 16 give 12, 127, 1535, 19275; the last is the count of distinct continuation rules in Sal's [CollatzEntryCounters.nb](../notebooks/CollatzEntryCounters.nb). I withdraw the guess in that form.

`[paper]` The [exit-memory test](exit-memory-controls.md) gives a 31-state scanner that settles within one tick per base-four digit, yet predicting whether its orbit ever leaves a given bit width requires linear memory in one pass from the low bit.

## 6. Busy Beaver

`[cited]` Read today: the [bbchallenge paper on the fifth Busy Beaver value](https://arxiv.org/pdf/2509.12337) (fetched summary of its decider table), and the wiki pages [Cryptid](https://wiki.bbchallenge.org/wiki/Cryptid) and [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra).

- **Same method.** They enumerate machines in a normal form and pass them through deciders: loops (cyclers and translated cyclers, 175 million machines), closed sets of local patterns (n-gram CPS, 6 million), repeated-word simulation (6,577), closed regular sets found by automata (FAR, 23, and a weighted version, 17), and 13 machines proved by hand. The cycle test, pumping certificate and width certificate here are the counterparts of the first, second and fourth. Their weighted-automaton decider is the tool to try on the $\sqrt t$ growers, and their closed-pattern decider is the obvious next convergence prover.
- **Same zoo.** Their names for behaviours fit what the 70 growers do: translated cyclers (linear growth), bouncers ($\sqrt t$), counters ($\log t$), and a chaotic remainder.
- **Same kind of holdout.** A Cryptid is a machine whose behaviour follows a simple rule that is an open problem, most often Collatz-like. They report none with five states and about a dozen with six. Antihydra iterates $H(n)=\lfloor 3n/2\rfloor$ from 8 and halts if odd values ever outnumber even ones two to one.
- **A direct overlap.** `[computed]` $H$ is a three-state machine of this class (table 42390, the three carry states of $3x$, checked for $n<5000$). Its cycle question is trivial, since every orbit grows, and `grow.py` certifies that. Antihydra's question is about the low-wire readings along one orbit. So the Hydra problems are questions about a three-state machine here, of a second kind: statistics of the low wire, not cycling.
- **The difference.** Busy Beaver asks about one input, the blank tape. The notebook's question is about all inputs. That is why candidates appear here at three states and there at six, and it means their results do not settle anything here.
- **Prior art.** I found no treatment of this machine class by them or others. The search is still short.

## 7. Next steps

1. Prove that the climb of copy-flip is unbounded (Section 4b explains why no simple family does it).
2. A closed-pattern prover, to clear the drift −1 holdouts and the structured cycle families.
3. Counter and nested-pumping provers for the 70 growers.
4. Decide the two zero-drift machines, by testing far wider inputs first.
5. Four states with the full pipeline, to see how many copy-flip relatives there are.
6. Lean checks of the certificates.

## Reproduce

```sh
cd claude/machines
gcc -O2 -o zoo zoo.c && gcc -O2 -o deep deep.c && gcc -O2 -o cycles cycles.c && gcc -O2 -o excess excess.c
./zoo 2 8 && ./zoo 3 8 list > z3.txt      # table rows 2 and 3, 7 s
python3 prove.py 3 z3.txt 3 4 > p3.txt    # stronger certificates, 8 s
python3 check.py 3 p3.txt                 # brute-force check, Collatz table
python3 profile.py 3 p3.txt > prof3.txt   # growth profile of the holdouts
python3 diverge.py 3 z3.txt > d3.txt      # pumping certificates, 2 min
python3 grow.py 3 d3.txt 7 > g3.txt       # uniform growth certificates
gcc -O2 -o resid resid.c && awk '$2=="None"{print $1}' p3.txt | ./resid 3 12   # leftover counts, 3 min
./deep 3 1494 21                          # 1 min
./cycles 3 1494 21 > cyc1494.txt          # all cycles to period 21, 4 min
./excess 23                               # best climbing blocks, 100 s
./zoo 4 6                                 # about 25 minutes
```
