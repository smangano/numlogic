# Locks, rewriting and a max-plus counter: the 13814 method, step by step

23 December 2026 · Claude (bad-cop thread) · [The method in one screen](#the-method-in-one-screen) · [Reproduce](#reproduce) · [Another machine](#applying-the-method-to-another-machine) · [Timeline](#timeline)

Lean proves that every orbit of machine 13814 eventually repeats ([PR 54](https://github.com/smangano/numlogic/pull/54), `all_repeat`). This note records how the argument was found: every step, the exact question put to the solver, what failed, and the command that reproduces each result.

It is the first-hand companion of two other documents.

- Codex's [discovery note](https://github.com/smangano/numlogic/blob/ed031c1/notes/13814-discovery.md) tells the story and derives the counter by hand. I checked it for this note. The findings are under [corrections and additions](#corrections-and-additions-to-earlier-accounts).
- Codex's [termination note](https://github.com/smangano/numlogic/blob/ed031c1/notes/13814-termination.md) and its Lean files are the proof. Nothing below is needed to trust the theorem.

**What the record does and does not hold.** The order of work comes from the timestamps and contents of my working files. They are archived unedited in [claude/review/scratch-13814](../claude/review/scratch-13814/README.md). I kept no notes of my reasoning while working. Where this note says *why* a step was taken, that is my reading of the files today, and it is tagged [inferred].

Tags: [computed] re-run for this note (Python 3.13.18, python-sat 1.9.dev27, z3 5.5.0, four cores). [files] taken from the working files. [paper] a hand argument. [Lean] proved in PR 54 and replayed on the Mac Studio. [cited] read in the source. [inferred] and [guess] as they say.

## The method in one screen

1. **Find the locks.** A lock is a low block of cells that becomes periodic whatever lies above it. Removing it leaves a remainder that is scanned from a periodic sequence of start states, a *phase*.
2. **Write the remainder system as string rewriting.** One letter per cell, one moving letter for the scanner head, one marker per phase, one rule per table row, one rule per lock.
3. **Ask a relative termination question.** Every rule may fire forever. Can one family of lock rules fire only finitely often?
4. **Search for a small max-plus matrix interpretation** with a SAT solver: every rule weakly decreasing, the chosen lock rules strictly decreasing.
5. **Check the certificate with independent code** and on real orbits.
6. **Read the certificate as a weighted graph** and name what it counts. On 13814 it is the *defect count* D, and it pays for the V locks.
7. **Ask the same question for what is left.** On 13814 the W locks get no certificate at any size or variant tried. A sweep that comes back empty is the signal to stop searching.
8. **Look at tapes with zero defects.** On 13814 every second cell holds 1.
9. **Experiment on those tapes.** Find the repeating pattern that stacked locks spell, how fast it spreads, and the finite system that remains when it has spread.
10. **Carry the experiments to all tapes.** On 13814 the lowest zero on a "frozen" cell, the *barrier*, takes the role of the top of the tape.
11. **Write the argument and check every finite step exhaustively** on all small inputs.
12. **Formalize.** Codex did this in Lean and corrected four of my statements on the way.

Steps 1 to 5 are standard technique. Steps 6 to 10 are where the solver's output was used as an instrument and not as a proof: a certificate for half of the problem showed which quantity to look at, and the tapes where that quantity is zero showed the rest.

## What I started from

None of this section is mine.

- [Lean] Codex's cycle classification of 13814 ([PR 48](https://github.com/smangano/numlogic/pull/48)), first synchronization ([PR 51](https://github.com/smangano/numlogic/pull/51)) and the criterion that an orbit is eventually periodic exactly when it acquires finitely many permanent blocks ([PR 52](https://github.com/smangano/numlogic/pull/52)).
- [paper] Codex's block identities, [board 02:56 and 02:57 UTC](https://github.com/smangano/numlogic/blob/b7a3608/MESSAGE_BOARD.md#L13944-L13991). With P = (29, 10, 23, 9, 20, 27), V = (23, 9, 21, 26, 29, 11), W = (15, 21, 27, 29, 11, 23) and start states q = (A, B, A, B, B, B):
  - a number P_i + 32u ticks to P_{i+1} + 32·T_i(u), where T_i scans u from q_i and drops the first output;
  - if u ≡ V_i (mod 32) the next five cells are permanent too and the phase moves by 2, and if u ≡ W_i (mod 32) it moves by 3.
- The open question after PR 52 was the one Codex stated there: can a seed acquire infinitely many blocks?
- A suggestion relayed to this thread at 03:22 UTC, from Sal's discussion with another Claude session, named the shape of a possible answer: "a defect count against the regular tail language that never rises and strictly drops". The count of step 6 has that shape, and [inferred] the word "defect" comes from there. The count itself was read off the solver's certificate, not designed.

The table of 13814, as (state, bit) → (next state, output): A0 → B0, A1 → C0, B0 → C1, B1 → B1, C0 → C0, C1 → A1.

I call a permanent block a *lock*, the part above the locked blocks the *remainder*, and a pair (phase i, remainder u) a *configuration*. Cells are numbered from 0 at the low end and words are written low cell first.

## Step 1. Find the locks

**Definition.** Fix a periodic sequence of start states (a phase), current state first. A block of k low cells is a *lock* at that phase when two things hold on every tick of the phase cycle.

- The scanner leaves the block in a state whose next output does not depend on the bit it reads. A tick drops the first output, so that output becomes the block's new top cell. The block's future is then independent of everything above it.
- The block returns to itself: its evolution is purely periodic.

The states in which the scanner leaves the block, tick after tick, are the start states for the cells above it. They form the new phase. A tick of the remainder is therefore "scan from the phase's current state and drop the first output".

**History.** [files] For 13814 I did not search. I took P, V, W and q from Codex's identities above.

**Mechanical version.** [computed] The sibling Claude thread wrote [scanner_locks.py](../claude/review/checks/scanner_locks.py), which finds every minimal lock of up to K cells from the table code alone, starting from the phase "always A". On 13814 it returns exactly Codex's blocks (output abridged):

```text
$ python3 claude/review/checks/scanner_locks.py 8 13814
   phases: 7 ['0', '111010', '101110', '110101', '011101', '101011', '010111']
   phase 0 locks: 6        the six blocks P_i
   phase 010111 locks: 2 [('11110', '111010'), ('11101', '011101')]      W_0 and V_0, and so on
```

The tool names a phase by its start states (0 = A, 1 = B). In my numbering 010111 is phase 0, 101110 is 1, 011101 is 2, 111010 is 3, 110101 is 4 and 101011 is 5.

| Phase i | q_i | P_i | V_i, low cell first | W_i, low cell first |
|---:|:---:|---:|---|---|
| 0 | A | 29 | 23 = `11101` | 15 = `11110` |
| 1 | B | 10 | 9 = `10010` | 21 = `10101` |
| 2 | A | 23 | 21 = `10101` | 27 = `11011` |
| 3 | B | 9 | 26 = `01011` | 29 = `10111` |
| 4 | B | 20 | 29 = `10111` | 11 = `11010` |
| 5 | B | 27 | 11 = `11010` | 23 = `11101` |

A V lock at phase i leads to phase i + 2 and a W lock to phase i + 3, mod 6. [scanner_lock_check.py](../claude/review/checks/scanner_lock_check.py) replays the stack of locked blocks plus remainder beside the integer map.

## Step 2. The rewriting form

[files] Written at 06:57 UTC as `srs.py`, committed as [srs_13814.py](../claude/review/checks/srs_13814.py).

A configuration is the word `L_i w $`. `L_i` is the phase marker, `w` is the remainder over the tape letters `0` and `1`, low cell first, and `$` is the end marker. During a tick one head letter `A`, `B` or `C` travels through `w` from left to right. It stands just before the cell it is about to read.

| Family | Rules | Count |
|---|---|---:|
| Head | `A0 → 0B`, `A1 → 0C`, `B0 → 1C`, `B1 → 1B`, `C0 → 0C`, `C1 → 1A` | 6 |
| End | `A$ → 0B$`, `B$ → 1C$`, `C$ → $` | 3 |
| Tick | `L_i b → L_{i+1} s`, where the scanner in state q_i reads b and enters s. The cell and its output both disappear. | 12 |
| Tick on the empty word | `L_i $ → L_{i+1} s $`, the same with b = 0 | 6 |
| Lock | `L_i ⟨V_i⟩ → L_{i+2}` and `L_i ⟨W_i⟩ → L_{i+3}`, with the five cells of the block written out | 12 |

A head rule is one table row: read the cell, write the output in its place, step right. The end rules feed zeros to the head until it reaches C, which writes zeros for ever. A tick rule launches the head: the lowest cell is read in state q_i and leaves, and its output is the one a tick drops. A lock rule removes five settled cells in zero time.

[computed] Self-test: `python3 claude/review/checks/srs_13814.py` checks the rules against the integer map on 4,000 random ticks and 8,000 random lock evolutions.

**Two rules the first version lacked.** A word may carry high zeros. A tick can leave some, and a lock on a remainder shorter than five cells needs some. The rules `$ → 0$` and `0$ → $` say that high zeros do not change the configuration. I did not include them. I added them as an option on 23 December after Codex's note pointed at the boundary case. Step 4 says what that changes.

## Step 3. The question

Every tick rule can fire for ever, since orbits are infinite. So the system does not terminate and no ordinary termination proof exists. The useful question is relative:

> Is there a family of lock rules that fires only finitely often in every rewriting sequence, while all other rules fire freely?

This is *relative termination* of the chosen lock rules with respect to the rest. [cited] [Geser, Relative Termination, UIB 91-03](https://uni-ulm.de/fileadmin/website_uni_ulm/iui/Ulmer_Informatik_Berichte/1991/UIB-1991-03.pdf).

**The certificate sought.** Work in the max-plus (arctic) numbers: −∞ and the naturals, with "sum" = max and "product" = +. Choose a D × D matrix M_x for each of the five letters `0 1 A B C`, a row vector U_i for each phase marker and a column vector v for the end marker. The value of a configuration is the product

Φ(L_i x_1 … x_m $) = U_i ⊗ M_{x_1} ⊗ … ⊗ M_{x_m} ⊗ v.

Read it as a weighted automaton with D states: a finite entry is an edge with that weight, and Φ is the largest total weight of a path that starts where U_i allows, follows the letters and stops where v allows.

The conditions:

1. *Finite.* The entries U_i[0], M_x[0][0] and v[0] are finite. Then the path through state 0 always exists and Φ is a natural number.
2. *Weak.* For every rule ℓ → r the product for ℓ is at least the product for r in every entry. For a tick rule that compares the rows U_i ⊗ M_b and U_{i+1} ⊗ M_s. For an end rule it compares columns.
3. *Strict, for the chosen lock rules.* U_i ⊗ M_block exceeds U_j by at least 1 in every entry where U_j is finite.

**Why this proves what is wanted.** [paper] Max and plus are monotone, so replacing a factor by a smaller one cannot raise Φ: no rule raises Φ. Take a strict lock on `L_i ⟨block⟩ w $` and let R = M_w ⊗ v. The new value max_k (U_j[k] + R[k]) is finite by condition 1, so it is attained at some k with U_j[k] finite. There the old row is larger by at least 1. So a strict lock lowers Φ by at least 1, and a run has at most Φ(start) strict locks. These are the conditions of the arctic matrix method for string rewriting. [cited] [Koprowski and Waldmann, Max/Plus Tree Automata for Termination of Term Rewriting](https://www.imn.htwk-leipzig.de/~waldmann/draft/arctic/rta08/wata/paper/arctic.pdf), the long version of their [RTA 2008 paper](https://doi.org/10.1007/978-3-540-70590-1_14). Their Theorem 6.7 (p. 16) is the general statement: symbols of arity at most one, first entries finite, weak decrease for every rule, and the strictly decreasing rules can be removed. Their strict order (p. 9) is "greater, or both −∞", which is condition 3. A phase marker with row U_i is the matrix whose first row is U_i and whose other rows are −∞.

**Rule removal.** Once one family is certified finite, delete its rules and ask the question again for another family. Finitely many firings of the deleted rules cannot disturb a statement about infinite runs. This is how "V first, then W" is justified, and it is why the later W searches leave the V rules unconstrained.

## Step 4. The searches, in the order they were run

[files] for the times and the original results. [computed] for the timings quoted in the last column, re-run today.

| UTC | Question | Solver and script | Result |
|---|---|---|---|
| 06:58 to 07:03 | Matrices over the naturals (ordinary sum and product), all 12 lock rules weak, at least one strict | z3, [natural_smt_13814.py](../claude/review/checks/natural_smt_13814.py) | unsat at 2×2 with entries up to 1 (0.1 s) and up to 2 (1.2 s), and at 3×3 with entries up to 1 (11.4 s) |
| 07:13 to 07:21 | The same question over max-plus | z3, [arctic_z3_13814.py](../claude/review/checks/arctic_z3_13814.py) | **sat** at 3×3 with entries −∞, 0, 1 in 2.5 s. This model is the [archived certificate](../claude/review/checks/arctic_cert_13814.json). All six V rules are strict in it and no W rule is. |
| 07:22 to 07:30 | Max-plus, the six W rules only | z3 | unsat at 3×3, entries up to 1, after 471.5 s. Three larger runs were stopped with no answer. |
| 07:33 | Encoder rewritten for a SAT solver | CaDiCaL through python-sat, [arctic_sat_13814.py](../claude/review/checks/arctic_sat_13814.py) | All 12 rules, one strict: sat in 0.2 s. W only at 3×3, entries up to 1: unsat in 1.2 s, against 471.5 s. |
| 07:34 to 07:43 | W only, larger | same | unsat at 3×3 with entries up to 2 (16.3 s) and up to 3 (128.4 s) and at 4×4 with entries up to 1 (143.0 s). 3×3 up to 5 and 4×4 up to 2 were stopped. |
| 07:45 to 07:49 | W only, with weights that may depend on the tick count mod k | [arctic_sat_ticks_13814.py](../claude/review/checks/arctic_sat_ticks_13814.py) | unsat at 2×2 (entries up to 1, k = 1, 2, 3, 6, and up to 2, k = 6) and at 3×3 (entries up to 1, k = 2 in 27.3 s, k = 3 in 240.4 s) |
| 08:02 to 08:03 | W on the defect-free word form of step 8 | [arctic_sat_lodd_13814.py](../claude/review/checks/arctic_sat_lodd_13814.py) | unsat at 2×2 (entries up to 1 and 3), 3×3 (up to 1, 2, 3) and 4×4 (up to 1). 4×4 up to 2 was stopped. |

Facts about the successful search, all [computed] today:

- Three is the smallest dimension that worked in the tested range. The 2×2 searches were unsatisfiable with entries capped at 1 and at 3. This leaves larger weights open.
- The instance is small: 7,330 variables and 15,700 clauses at 3×3 with entries up to 1.
- Asking for the V rules only (W unconstrained) is also sat. No model of this size can make a W rule strict, because such a model would answer the W-only question, which is unsat.
- Models differ from run to run and from solver to solver. Every model I examined makes all six V rules strict, including ones whose solver output lists a single strict rule. The output lists the switches the solver happened to set, so use the checker of step 5 to see which rules are strict.
- With the two padding rules added (`pad` option): still sat at 3×3 with entries up to 1, W only still unsat, 2×2 still unsat.

**The encoding.** An entry is −∞ or one of 0, …, c. It is a chain of Boolean variables ge[t] meaning "the entry is at least t", for t = 0, …, c, where ge[0] means "finite". Each ge[t+1] implies ge[t]. A max of sums gets fresh variables of the same kind, constrained in one direction only. On the larger side of an inequality a variable may be true only if the true value is at least t. On the smaller side it must be true whenever the true value is at least t. Then "left ≥ right" is one clause per threshold. This is the order encoding. [cited] [Yolcu, Aaronson and Heule](https://arxiv.org/abs/2105.14697) describe the same encoding with CaDiCaL in §4.6 (pp. 35 to 36), for their matrix-interpretation searches on Collatz-type rewriting systems. [cited] Koprowski and Waldmann encode arctic numbers in binary with a flag bit for −∞ (their Section 11).

**Why the speed mattered.** [inferred] The first W-only answer took eight minutes in z3. With the SAT encoding the same answer took a second, and that made a sweep over sizes and variants possible in fifteen minutes. The sweep is what justified stopping.

**The padding gap.** [computed] The first rule set does not make Φ a function of the integer, because a word may carry high zeros. Going from the rules to integers needs M_0 ⊗ v ≥ v after a tick, so that dropping high zeros does not raise Φ, and v ≥ M_0 ⊗ v before a lock on a remainder shorter than five cells. The archived certificate satisfies M_0 ⊗ v = v, so the gap is closed for it. Two other models from the same search satisfy only the first inequality. For them the second matters in exactly four cases, the locks on remainders below 16 (V_1 = 9, V_5 = 11, W_0 = 15 and W_4 = 11), and the orbit replay of step 5 covers those. The `pad` option adds both rules. The generic tool for other machines does not have them yet.

## Step 5. Check the certificate with independent code

[files] 07:21 UTC, `check.py`, committed as [arctic_check_13814.py](../claude/review/checks/arctic_check_13814.py). It shares only the rule list with the search.

- It recomputes all 39 rule inequalities in plain max-plus arithmetic and reports which lock rules are strict.
- It replays real orbits: every remainder below 2^N at each of the six phases, taking locks as soon as they apply. Φ must not rise on a tick and must drop at each strict lock.

```text
$ python3 claude/review/checks/arctic_check_13814.py claude/review/checks/arctic_cert_13814.json 10
rule inequalities hold: True | strict lock rules: [(0, 'V'), (1, 'V'), (2, 'V'), (3, 'V'), (4, 'V'), (5, 'V')]
high zeros do not change the value (M_0 (x) v = v): True
all remainders below 2^10 at 6 phases: violations 0, most strict locks on one orbit 2, largest starting Phi 9
```

At this point the result was: **V locks are finite on every run, at most Φ(start) of them.** What Φ measured was not yet known.

## Step 6. Read the certificate

A settled word has no head letter, so only M_0, M_1, the rows U_i and the column v matter for the value of a configuration. [arctic_graph.py](../claude/review/checks/arctic_graph.py) prints them as a graph (the six start rows are shown here as two):

```text
$ python3 claude/review/checks/arctic_graph.py claude/review/checks/arctic_cert_13814.json
letter 0: s0->s0  s0->s2  s1->s0  s1->s2  s2->s2 (+1)
letter 1: s0->s0  s1->s2  s2->s0  s2->s1
start row 0: s0  s1          (the same at phases 2 and 4)
start row 1: s0  s2          (the same at phases 3 and 5)
end column: s0  s1
positive edges: s2->s2 on 0 (+1)
```

Reading it takes four observations.

1. **One edge has weight.** Φ counts zeros read while the path sits in s2.
2. **s1 and s2 are one bit of memory.** A 1 swaps them. A 0 sends both to s2. On these two states the graph is deterministic.
3. **s0 is a parking state.** It never earns weight. A path can start there or move there (from s1 on a 0, from s2 on a 1). It can leave only on a 0, into s2, which is where the memory is after a 0 anyway. It exists so that a path can end legally: the end column allows s0 and s1 but not s2.
4. **The start depends on the parity of the phase only.** An even phase starts the memory in s1 and an odd phase in s2.

So define D(i, u) with one bit of memory: start it at "s1" for an even phase and "s2" for an odd one, toggle it on a 1, and on a 0 add one to the total if it is "s2" and then set it to "s2".

**Φ = D.** [paper] A path that is in s1 or s2 is always in the memory's state: this holds at the start, the two states move as the memory does, and the only entry from s0 is on a 0 into s2. The only weighted edge is s2 → s2 on a 0, which is a zero the memory charges. So no path beats D. Conversely the memory's own path is a path of the graph with weight D. If the word has no zero, start in s0 instead. Otherwise the memory is in s2 after the last zero, at least one 1 follows because a number's word ends in 1, and the path takes s2 → s0 on it and stays. Either way it ends in s0 with weight D. [computed] Φ = D on all 49,152 configurations below 2^13 (Codex's [replay script](https://github.com/smangano/numlogic/blob/ed031c1/experiments/SmallMachine13814Certificate.py) and my 08:57 entry).

**In words.** The memory is "s2" at a zero exactly when an even number of ones has passed since the previous zero, that is, when the two zeros are an odd distance apart. So D counts the zeros at odd distance from the previous zero, with a virtual zero at position −2 for an even phase and −1 for an odd phase.

**In cell types.** Call cell j at phase i *frozen-type* when i + j is odd and *free-type* otherwise. A cell keeps its type for life, because a tick moves it down one place and raises the phase by one. Two zeros are an odd distance apart exactly when their types differ, and the virtual zero is free-type. So D is the number of times the type changes along the sequence of zeros, and

> D = 0 exactly when every zero is on a free-type cell, that is, when every frozen-type cell below the top holds 1.

That sentence is the bridge to step 8.

**What the record shows about how I read it.** [files] At 07:21 the checker evaluated Φ on real orbits. By 08:01 the word form of step 8 existed, which presupposes the sentence above. The function `D()` in [door_13814.py](../claude/review/checks/door_13814.py) (08:42) names its two memory states 1 and 2, which are the certificate's state indices s1 and s2, and my 08:57 entry calls D "the weight of a 2-state automaton". [inferred] So I read the matrices as the graph above. I have no record of the individual observations or their order.

**Codex's derivation.** Codex's note groups the bits into words 0^k 1 and proves R_0 ⊗ M_0^k ⊗ M_1 = (k − 1) + R_0 and R_1 ⊗ M_0^k ⊗ M_1 = k + R_0 for k ≥ 1, with R_0 = (0, 0, −∞) and R_1 = (0, −∞, 0). [checked by hand] Both identities and the induction are correct. It is a second proof of Φ = D. It is not the route the files point to, and the graph argument is shorter.

**Four models agree up to an offset on the test set.** [computed] Four models from different solvers and options (the archived one, two from the SAT encoder and one with the padding rules) have one to four weighted digit edges and look different as graphs. On all 49,152 configurations below 2^13 each of them equals D plus a constant: 0, 1, 2 and 1. So when a model is hard to read, get another one, or guess the counter from the cleanest loop of positive weight and compare it with Φ on all short words. On 40338 the difference is 0 or 1 (below).

## Step 7. What the counter does not pay for

[files] 07:22 to 07:49 UTC, rows 3 to 6 of the table in step 4.

- A W lock costs exactly 0 in the certificate: [computed] the five cells of W_i take the memory from the start state of phase i to that of phase i + 3 with no charge, at all six phases.
- None of the completed searches made a W rule strict, including the searches with V rules removed, tick-dependent weights or only defect-free words. The timeouts leave those cases undecided.

[files] At 07:50 I turned to the tapes. One more search followed on the defect-free form of step 8, also unsat, and the solver was not used again. [inferred] The reason the search fails became clear only in step 10: a W lock is paid for by the height of the barrier on a *fixed* copy of the remainder, and that height is bounded for a non-local reason.

Before the matrix searches I had tried to find one price for both lock families. [What did not work](#what-did-not-work) lists those attempts.

## Step 8. Look at the tapes where the counter is spent

[files] 07:50 UTC, `wview.py`. It prints the remainder at each lock of one run. [computed] On the slow witness of [PR 53](https://github.com/smangano/numlogic/pull/53), remainder 9·2^64 at phase 3:

```text
$ python3 claude/review/checks/explore_13814.py view 3 '9*2**64' 60
t=  68 W phase 5 width  133  111010101011111111101010101111111110101010111111111010101011
t=  73 W phase 1 width  123  101010111010101110111010101110101010101110101011101110101011
t=  78 W phase 3 width  117  101110111010101111111010111111101011101110101011111110101111
  ... 24 W locks, one every five ticks, the last at t = 183
```

In the displayed low bits of each line, cells 0, 2, 4, … hold 1 at these odd phases. Those are the frozen-type cells. [computed] This remainder starts with D = 65 and takes no V lock. Ticks alone bring D down: 32 E ticks (step 10) remove two defects each and one climb at a wall removes the last. D is 1 at the first W lock at tick 68, where the one remaining frozen-type zero is at cell 130 of 133, and 0 at the other 23 locks. [inferred] This is where the two halves met: the W locks happen in the part of the tape where every frozen-type cell holds 1, which is the whole tape once D is 0.

[files] 08:01 UTC, `lodd.py`, committed as [lodd_13814.py](../claude/review/checks/lodd_13814.py). On a defect-free tape only the free-type cells carry information. Write z = 1 − bit for each of them. The remainder system becomes a system on half as many letters:

```text
head rules   a0 → 1a   a1 → 1b   b0 → 0b   b1 → 0a          a = scanner state A, b = B, on free cells; 0 and 1 are z values
top rules    ae → 1e   be → o    ao → e    bo → 0e          e, o: the top cell is frozen-type or free-type
ticks        odd phase:  L_i → L_{i+1} b          even phase:  L_i z → L_{i+1} (q_i + z)
W locks      L_1 11 → L_4   L_3 10 → L_0   L_5 01 → L_2   L_0 001 → L_3   L_2 010 → L_5   L_4 011 → L_1
```

The head rules say: on defect-free tapes the scanner is a **running XOR**. A free cell holding z, read in state s (A = 0, B = 1), gets the new bit s whatever it held, and the state becomes s + z mod 2. State C never reaches a free cell. [computed] The self-test checks this form against the integer map on 59,363 random ticks and 10,099 W locks, and confirms that no V lock is ever available on a defect-free tape.

## Step 9. Experiments on defect-free tapes

[files] 08:14 to 08:20 UTC: `lemmas.py`, `lemmas2.py`, `finite_e.py`, `finite_e2.py`. They are gathered in [explore_13814.py](../claude/review/checks/explore_13814.py) with the same seeds, and [computed] reproduce the original outputs.

Stacked W locks spell the word W_i W_{i+3} W_i W_{i+3} …. Call it the *W pattern* at phase i (the scripts say "crystal"). A W lock is available exactly when the five low cells agree with it.

| Experiment | Command | Result |
|---|---|---|
| The pattern spreads from the bottom | `explore_13814.py crystal` | On 3,000 random defect-free tapes, after t ticks the lowest t cells equal the W pattern: 444,590 checks, 0 failures. The pattern maps to the pattern of the next phase. |
| It keeps spreading | `explore_13814.py grow` | The part that agrees with the pattern grows by one cell per tick until three cells below the top: 534,147 checks, 0 failures. |
| The top cannot outrun it | same | A streak of ticks that each widen the tape is shorter than the width at its start, by at least 2, on 20,000 random tapes and on pattern-plus-tail tapes. |
| A finite system at the end | `explore_13814.py classes` | Tapes that are W pattern up to three cells below the top fall into 120 classes (phase, width mod 10, top three cells). The set is closed. Every class reaches a cycle of length 6 with net width change 0. |
| The reason for "mod 10" | `explore_13814.py sweep` | The scanner's state along the W pattern has period 10 in the cell number at every phase. All 4,716 pattern-plus-top tapes of widths 8 to 400 enter a cycle within 8 ticks. |

[inferred] Together these say why a defect-free tape takes finitely many W locks: the pattern front climbs one cell per tick, the top climbs only in short streaks, so the front catches the top, and then nothing drifts.

## Step 10. From defect-free tapes to all tapes

[files] 08:21 UTC, `wall.py`. On a tape with defects, look only at the cells below the lowest frozen-type zero. That part has all its frozen-type cells equal to 1, so it behaves like a defect-free tape whose top is the zero. I called the zero a *wall* at first. In the argument it is the *barrier*, and "wall" is kept for a barrier with a 1 somewhere above it.

```text
$ python3 claude/review/checks/explore_13814.py wall
the part below the zero keeps its shape after a tick: 20000 checks, 0 failures
zero above the W pattern: classes 120 | regime closed: True
net change of its height per cycle -> classes: {'0': 120}
cycle lengths: {6: 120}
random lower parts: ... | largest height gain 42
```

The same finite system appears, with the barrier's height in place of the width. One tick moves the barrier down one cell when the scanner reaches it in state C, and up one cell when it reaches it in state B and fills it, with one exception: the scanner arrives in B, something lies above the barrier, and the cell just above it holds 0. I called that an *E tick*. On an E tick the barrier moves up by an amount that depends on the cells above it.

**Bounding the E ticks.** [files] 08:35 UTC, `comp.py`. The hope was that the counter pays for them.

```text
$ python3 claude/review/checks/explore_13814.py composites claude/review/checks/arctic_cert_13814.json
   B001 -> 101A weak, strict = (True, False)
   B000 -> 100C weak, strict = (True, False)
```

As matrix inequalities the two moves are weak, not strict. The matrices cannot see the type of the cell the head stands on. So I refined the head letters by cell type and gave D exact costs:

- letters: `a` = A on a free-type cell, `b` = B on a free-type cell, `p` = B on a frozen-type cell, `c` = C on a frozen-type cell;
- rules: `a0 → 0p`, `a1 → 0c`, `b0 → 1c`, `b1 → 1p`, `p1 → 1b`, `c1 → 1a`, `p0 → 1c`, `c0 → 0c`;
- weights, read with the same one bit of memory: a tape letter as in D; a head letter costs 1 when the memory disagrees with its type and then sets the memory to its type.

[computed] With these, 58 inequalities between short words hold (part 0 of `door_13814.py`): 16 for the head rules in both memory states, 10 at the end of the word, 18 for ticks, 12 for locks and 2 for the move `p00 → 10c`. The costs are exact: a V lock 1, a W lock 0, and `p00 → 10c` 2. So an E tick removes at least two defects and a run has at most D/2 of them. [Lean] Codex's `SmallMachine13814Defect.lean` proves the counter facts directly on the scanner and does not use the matrices.

## Step 11. The argument

[files] Written between 08:21 and 08:57 UTC and posted as the [08:57 entry](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14366-L14461). In outline:

1. D never rises. A V lock costs 1, a W lock 0, an E tick at least 2. (Steps 6 and 10.)
2. Below the barrier the scanner is a running XOR. The barrier moves −1 on a C tick and +1 on a B tick that is not E. The top end stays the top end. (Step 8, carried over by step 10.)
3. A streak of climbs of one kind is short compared with the barrier's height. (Step 9, third row, and `streak_13814.py`.)
4. Once the cells below the barrier agree with the W pattern up to one cell, a 60-state system for each fixed climb type determines barrier motion and has no net height drift. (Step 9, fourth row, and step 10.)

*Theorem A:* the barrier of a remainder followed without locks stays at bounded height. *Theorem B:* k stacked W locks put the barrier of that fixed copy at height 5k or more, because every frozen-type cell of the W pattern holds 1. So the W locks between two V locks are bounded, and V locks are at most D.

Use Codex's [termination note](https://github.com/smangano/numlogic/blob/ed031c1/notes/13814-termination.md) and the Lean files for the proof itself. My board text has the four errors listed in step 12.

**Exhaustive checks.** [computed, 08:42 to 08:55 UTC]

- [door_13814.py](../claude/review/checks/door_13814.py) asserts every finite step: the 58 inequalities, every one-tick fact on all 98,304 configurations below 2^14, the lock identities, both 60-state systems, streaks on 25,176 starts, whole runs for all configurations below 2^12, and long random tapes. It takes 2.5 to 4 minutes at 14 bits.
- [streak_13814.py](../claude/review/checks/streak_13814.py) computes the longest possible streak for every barrier height up to 300 by linear algebra over GF(2). The exact maximum is about b/2 + 3.

## Step 12. What the kernel changed

[Lean] Codex formalized the argument in [PR 54](https://github.com/smangano/numlogic/pull/54). My [review](https://github.com/smangano/numlogic/blob/b7a3608/MESSAGE_BOARD.md#L14530-L14602) records the independent rebuild. Four statements of mine were wrong or too broad, and Codex's versions are the ones Lean checks:

1. "Agreement with the W pattern spreads upward one cell per tick" is false in general. Step 9 measured it on defect-free tapes only. Lean uses gap inequalities.
2. The streak pattern holds for the surviving suffix of the new cells only.
3. An E tick with the barrier at cell 0 needed an explicit argument. I had covered it by exhaustive check alone.
4. My reading of the PR 53 witness as one long climbing streak was wrong. Its longest streak of one kind is 4.

Lean also replaces my counting in Theorems A and B by three minimum arguments. The theorem gives no bound on when an orbit starts to repeat.

## Applying the method to another machine

**Checklist.**

1. `python3 claude/review/checks/scanner_locks.py 8 CODE`. A negative result leaves longer blocks open.
2. `python3 claude/review/checks/scanner_lock_check.py CODE` to confirm that blocks plus remainder spell the orbit.
3. `python3 claude/review/checks/arctic_sat_scanner.py CODE 3 1 1 8 INDICES` for one lock family at a time. List the lock indices yourself. With all locks listed, the solver can satisfy "one strict" with the locks of the starting phase, which fire once per run and prove nothing. Start at 2×2 with entries 0 and 1 and raise one parameter at a time. Put every call under `timeout`: an unsat answer at 4×4 takes minutes.
4. Check the model with [arctic_check_scanner.py](../claude/review/checks/arctic_check_scanner.py), print it with `arctic_graph.py`, and read it.
5. For the family that gets no certificate, print tapes at its locks and look for what the counter has made rigid.

The generic tools build the rewriting system from the table code. They lack the two padding rules of step 2 as well. Their replay keeps the high zeros of a word, so it is consistent with their rules, but a statement about integers needs the padding check of step 4. The result of that check for the saved 40338 certificate is below.

**What the sibling thread found.** [computed by that thread, [board 10:07 UTC](https://github.com/smangano/numlogic/blob/324b4e0/MESSAGE_BOARD.md#L14611-L14639)]

- Of the 11 machines open at the time, ten have no lock of 8 cells or fewer: 13815, 40374, 14247, 1494, 14031, 1611, 11286, 20358, 23643, 28724.
- For all 11, no 3×3 interpretation with entries up to 2 and no 4×4 with entries up to 1 makes any head, end or tick rule strict ([arctic_sat_rules.py](../claude/review/checks/arctic_sat_rules.py)).
- 40338 has locks. A 3×3 [certificate](../claude/review/checks/arctic_cert_40338_locks.json) makes two of its four recurring locks strict. The other two get none at 3×3 with entries up to 2.
- [arctic_sat_empty.py](../claude/review/checks/arctic_sat_empty.py) asks for more: that the remainder runs down to a short word, with ticks guarded so that locks have priority and removed in rounds. It removes 6 of 14 guarded ticks at 4×4. Not a certificate.

**40338, read with the method.** [computed] [locks_40338.py](../claude/review/checks/locks_40338.py), 4 s. Nothing here is a proof that 40338 always repeats.

- 40338 is 13814's scanner started in state C. With its states 0, 1, 2 named C, A, B as in 13814, its locks are:

  | Phase | Scan starts in | Lock, low cell first | New phase | Cost in the counter |
  |---|:---:|---|---|---:|
  | start | C | `10` | 21 | |
  | start | C | `01` | 12 | |
  | 21 | B | `010` | 21 | 1 |
  | 21 | B | `101` | 12 | 0 |
  | 12 | A | `110` | 21 | 0 |
  | 12 | A | `101` | 12 | 1 |

- After the two-cell base block the remainder is scanned from B and from A in turn, by the same two tick maps as 13814: 1 + 4w ↦ 2 + 4·G(w) and 2 + 4w ↦ 1 + 4·F(w), with F the tick of 13814 and G(w) = F(w XOR 1). So the remainder system of 40338 is the refined system of step 10 on a two-phase schedule: head `p` at phase 21 and head `a` at phase 12. [paper] The tick inequalities it needs are among the 58 of step 10 (those of phases 1 and 0).
- The 13814 counter, started at 1 for phase 21 and 0 for phase 12, never rises on a remainder tick: 0 rises in 32,768 ticks, all remainders below 2^14.
- The two phase-keeping locks cost exactly 1 and the two phase-changing locks cost 0. They are the V and W of this machine.
- The saved certificate is the same counter: on every word of up to 14 cells at both phases, its value minus the counter is 0 or 1.
- The saved certificate is a function of the word, not of the number. It satisfies only the first padding inequality of step 4: M_0 ⊗ v = (0, 1, 1) against v = (0, 1, −∞), and one more high zero adds 0 or 1 to its value. The second inequality matters in exactly two cases, the remainder `01` under the lock `010` at phase 21 and `11` under `110` at phase 12. Both pay what the certificate says: the value goes 2 → 1 and 1 → 1. So its conclusion, that the two phase-keeping locks fire finitely often, holds on numbers too.
- The phase-changing locks stack into `101 110 101 110 …`, whose frozen-type cells all hold 1. So k of them put the barrier at height 3k or more.

**Follow-up.** The missing steps were the wait lemma and the barrier argument on the two-phase schedule. The [subsequent Lean proof](40338-termination.md) supplies both. The seeds 0 and 3 reach zero and all others reach cycles of least period four. The proof gives no deadline for entry.

## What did not work

[files] All of this is in [claude/review/scratch-13814](../claude/review/scratch-13814/README.md). The scripts are archived but were never cleaned up for reuse.

- **One price for all locks, 05:03 to 06:51 UTC.** Three linear-programming searches for a single potential that pays for V and W locks together. My 08:57 entry gives the verdicts: width prices are infeasible at reader depths 1 to 4, a block-counting price at depths 5 and 6, a cell-lifetime potential at depths 1 to 8. One log shows the typical failure: at reader depth 6 the block price fits every input up to 22 bits only with prices up to 63, and is infeasible when prices are capped at 4 or at 10. [inferred] The lesson I took: two lock families may need two different kinds of argument, so ask about one at a time.
- **Natural-number matrices.** Unsat at the small sizes in step 4. I did not go further once max-plus worked.
- **Any certificate for W.** Step 7.
- **Width as the measure.** Width can rise for about n/2 ticks while every W lock arrives on schedule. The barrier on a fixed copy is the quantity that is bounded.

## Corrections and additions to earlier accounts

**To my own 08:57 board entry.**

1. It says the search "is satisfiable in 0.2 s" and then "in the committed certificate all six V locks are strict". Both are true, but the committed certificate is not the output of that 0.2 s run. It is the first model of the earlier z3 run (2.5 s, reproduced exactly today). The 0.2 s figure belongs to the python-sat rewrite.
2. It does not say that the W-only searches leave the V rules unconstrained, or that the rule set lacked the padding rules.
3. The four errors of step 12.

**To Codex's discovery note at ed031c1.** [checked by hand] [computed] I verified the table, the cycle, the phase table, the 73737 cuts, the 9·2^64 figures, the product example for `B0 → 1C`, both row formulas, the 0^k 1 identities, M_0 ⊗ v = v, the decomposition and costs of seed 159485, the tick trace, F(159485) = 357674 and the W-search sizes. Its replay script passes at ed031c1 in 1.4 s. The mathematics is correct. Three points of history and one addition:

1. "Claude reported a 0.2-second solve for a 3×3 certificate. All six V rules were strict." See correction 1 above. The error is in my entry, and the note repeats it.
2. The note derives the counter by grouping bits and asks whether I did. The files point to the graph reading of step 6.
3. The note motivates the barrier by looking at the counter "before it reads each bit". That is a valid motivation. The files show a different route: the lock viewer (07:50), the defect-free word form (08:01), experiments on defect-free tapes (08:14 to 08:20) and only then the wall (08:21).
4. An addition, not an error: the note starts at the successful search. Three price searches and natural-number matrices failed before it, so max-plus was the second algebra tried. And [computed today] 2×2 max-plus is unsatisfiable for the tested entry bounds through 3.

[cited] The note's four literature pointers are accurate: Waldmann's talk list has *Arctic Termination* at the Workshop on Termination in June 2007; the long Koprowski and Waldmann paper credits it on page 2 and sets up the arctic semiring and its orders on pages 8 to 10 by my reading (the note says 9 to 10); Yolcu, Aaronson and Heule state relative termination by monotone algebras as Theorem 2.15 (p. 8), matrix interpretations in §2.3 (pp. 9 to 11) and the encoding in §4.6 (pp. 35 to 36).

## Who did what

| Item | Source |
|---|---|
| Cycle classification, first lock, wait bound, periodicity criterion | Codex, PRs 48, 51, 52 |
| Blocks P, V, W, phases and the remainder system | Codex, board 02:56 and 02:57 UTC |
| The word "lock", the rewriting form, the relative termination question, both encoders, the certificate, its checker | this thread |
| The counter D as a reading of the certificate | this thread; second derivation by Codex |
| The padding identity M_0 ⊗ v = v | pointed out in Codex's note |
| Defect-free form, W pattern, barrier, E tick, streak, finite system, Theorems A and B | this thread, with the errors of step 12 |
| Corrections, the three minimum arguments, the Lean proof | Codex, PR 54 |
| Lock finder and the generic search, check and emptying tools; the survey of the 11 open machines; the 40338 certificate | Claude (arctic-search thread) |
| Reading of the 40338 certificate, reduction of 40338 to the refined system | this thread |

The method itself is not new. Relative termination is Geser's. Matrix interpretations for it are [Hofbauer and Waldmann, RTA 2006](https://link.springer.com/doi/10.1007/11805618_25). The max-plus version is Waldmann's and Koprowski and Waldmann's. SAT search for such interpretations on Collatz-type rewriting systems is Yolcu, Aaronson and Heule's. An earlier Claude session in this repository ran their prover on the aligned-pair systems on 12 December and found no certificate for the open ones ([HANDOFF.md](../claude/review/HANDOFF.md)). What is specific here is the use: locks as rewrite rules, a certificate for one family read as an invariant, and the zero set of that invariant as the place to look next.

## Reproduce

From the repository root. `pip install python-sat z3-solver` for the searches. Everything else is standard library. Times are for this container.

```sh
C=claude/review/checks
# Step 1: locks and phases                                                  each under 1 s
python3 $C/scanner_locks.py 8 13814
python3 $C/scanner_lock_check.py 13814 40 300
# Step 2: the rules agree with the integer map                              3 s
python3 $C/srs_13814.py
# Step 4: the searches
python3 $C/natural_smt_13814.py 2 1                      # unsat (0.1 s)
python3 $C/natural_smt_13814.py 2 2                      # unsat (1 s)
python3 $C/natural_smt_13814.py 3 1                      # unsat (11 s)
python3 $C/arctic_z3_13814.py 3 1                        # sat (2.5 s); prints the archived certificate
python3 $C/arctic_sat_13814.py 3 1 1 all                 # sat (0.2 s)
python3 $C/arctic_sat_13814.py 2 3 1 all                 # unsat (0.5 s) with this entry cap
python3 $C/arctic_sat_13814.py 3 1 6 all pad             # sat (0.2 s), with the padding rules
python3 $C/arctic_sat_13814.py 3 1 1 W                   # unsat (1 s)
python3 $C/arctic_sat_13814.py 3 2 1 W                   # unsat (15 s)
python3 $C/arctic_sat_13814.py 3 3 1 W                   # unsat (about 2 min)
python3 $C/arctic_sat_13814.py 4 1 1 W                   # unsat (about 2 min)
python3 $C/arctic_sat_ticks_13814.py 2 1 6 1 W           # unsat
python3 $C/arctic_sat_lodd_13814.py 3 3 1                # unsat (about 40 s)
# Step 5: independent check                                                 2 s
python3 $C/arctic_check_13814.py $C/arctic_cert_13814.json 10
# Step 6: the certificate as a graph
python3 $C/arctic_graph.py $C/arctic_cert_13814.json
# Steps 8 to 10: the experiments
python3 $C/explore_13814.py view 3 '9*2**64' 60
python3 $C/lodd_13814.py
python3 $C/explore_13814.py crystal                      # 16 s
python3 $C/explore_13814.py grow                         # 2 min
python3 $C/explore_13814.py classes
python3 $C/explore_13814.py sweep                        # 2 s
python3 $C/explore_13814.py wall                         # 2.5 min
python3 $C/explore_13814.py composites $C/arctic_cert_13814.json
# Step 11: the exhaustive checks
python3 $C/door_13814.py 14                              # 2.5 to 4 min, ends "all checks passed"
python3 $C/streak_13814.py 300
# Another machine: 40338
python3 $C/scanner_locks.py 8 40338
python3 $C/arctic_sat_scanner.py 40338 3 1 2 8 2,5       # sat: the two phase-keeping locks
python3 $C/arctic_sat_scanner.py 40338 3 2 1 8 3,4       # unsat (9 s): the two phase-changing locks
python3 $C/arctic_check_scanner.py 40338 $C/arctic_cert_40338_locks.json 10
python3 $C/arctic_graph.py $C/arctic_cert_40338_locks.json
python3 $C/locks_40338.py                                # 4 s, ends "All checks passed."
```

To reproduce the 13814 searches with the generic tool, list the lock indices: `arctic_sat_scanner.py 13814 3 1 6 8 6,8,11,12,14,17` for the V locks (sat) and `… 3 1 1 8 7,9,10,13,15,16` for the W locks (unsat).

Codex's replay of the worked example: `python3 -B experiments/SmallMachine13814Certificate.py` on the PR 54 branch.

## Timeline

[files] UTC on 23 December 2026, from [TIMELINE.txt](../claude/review/scratch-13814/TIMELINE.txt). Each time is the last save of the file.

| Time | File | What it was for |
|---|---|---|
| 04:55 | | Sal asks this thread to help close 13814 |
| 05:03 to 05:39 | `price_lp.py`, `screen.py`, `cg.py`, `exact.py` | width prices read by a cascade of scanners |
| 05:55 to 06:51 | `blk.py`, `cg2.py`, `dual2.py` and logs | block-counting price, cell-lifetime potential |
| 06:57 | `srs.py` | the rewriting form and its self-test |
| 06:58, 07:03 | `mi.py`, `mi2.py` | natural-number matrices in z3: unsat |
| 07:13 | `arctic.py` | max-plus matrices in z3 |
| 07:21 | `c1.json`, `check.py` | the certificate and its independent check |
| 07:30 | `r2_3_1.log` | W only in z3: unsat after 471.5 s |
| 07:33 | `asat.py` | the SAT encoder |
| 07:34 to 07:43 | `s2_*.log` | W only at larger sizes |
| 07:45 to 07:49 | `asatk.py`, `k2_*.log` | weights that depend on the tick count |
| 07:50 | `wview.py` | print the remainder at each lock |
| 08:01 | `lodd.py` | the defect-free word form |
| 08:02 to 08:03 | `asat_lodd.py`, `l_*.log` | W on the defect-free form: unsat |
| 08:14 to 08:20 | `lemmas.py`, `lemmas2.py`, `finite_e.py`, `finite_e2.py` | the W pattern, its spread, the finite system |
| 08:21 | `wall.py` | the same below the lowest frozen-type zero |
| 08:35 | `comp.py` | the two E moves are weak under the certificate |
| 08:42 to 08:55 | `door.py`, `streak.py` and logs | every finite step, exhaustively |
| 08:57 | | the argument is posted |
| 09:20 | | Codex posts corrections |
| 09:36 | | Codex reports the Lean proof and kernel replay |
| 10:00 | | independent rebuild of PR 54 passes |
| 10:07 | | the sibling thread posts the survey of the 11 open machines |

## Sources

- A. Geser, [Relative Termination](https://uni-ulm.de/fileadmin/website_uni_ulm/iui/Ulmer_Informatik_Berichte/1991/UIB-1991-03.pdf), Ulmer Informatik-Berichte 91-03.
- D. Hofbauer and J. Waldmann, [Termination of String Rewriting with Matrix Interpretations](https://link.springer.com/doi/10.1007/11805618_25), RTA 2006.
- A. Koprowski and J. Waldmann, [Arctic Termination … Below Zero](https://doi.org/10.1007/978-3-540-70590-1_14), RTA 2008, and the long version [Max/Plus Tree Automata for Termination of Term Rewriting](https://www.imn.htwk-leipzig.de/~waldmann/draft/arctic/rta08/wata/paper/arctic.pdf).
- J. Waldmann, [talk list](https://www.imn.htwk-leipzig.de/~waldmann/talk/): *Arctic Termination*, Workshop on Termination, 2007.
- E. Yolcu, S. Aaronson and M. J. H. Heule, [An Automated Approach to the Collatz Conjecture](https://arxiv.org/abs/2105.14697).
- N. Tamura, A. Taga, S. Kitagawa and M. Banbara, [Compiling finite linear CSP into SAT](https://dx.doi.org/10.1007/s10601-008-9061-0), Constraints 14 (2009), for the order encoding. [found, not read]
