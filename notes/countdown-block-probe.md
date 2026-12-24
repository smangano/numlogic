# A five-state machine that defeats every finite countdown reader

**24 December 2026.** The control machine's stopping time is exactly the number of ones in its input. That is at most its bit length. Yet **no finite-state reader can prove this deadline in our marked representation**, even with any fixed number of extra ticks. A reader with one unbounded counter suffices.

SAT recovered the four repeating blocks in this example. We designed the control by hand before asking the solver to recover them. [Lean verifies the separation](#lean-verification) directly from the five-state table. The two open machines failed much earlier consistency checks at the tested block lengths. Both of their deadlines remain open.

## The machine and the proof obligation

One tick F starts in A, scans low bits first followed by zeros forever, and discards the first emitted bit. An entry such as B0 means to emit 0 and enter state B.

| State | On 0 | On 1 | Weight |
|---|---|---|---:|
| A | A0 | B0 | 0 |
| B | C0 | P0 | 1 |
| C | C0 | C1 | 1 |
| P | Q0 | Q1 | 2 |
| Q | C1 | P1 | 2 |

Check each row. The input bit minus the output bit is the change in weight. The first emission is always zero. Zero stays in A. A positive word leaves A and eventually reaches C on the zero extension. Summing the changes gives **one fewer 1 per positive tick**. Thus zero is the only cycle.

Write the current value y low bit first, inserting `#` after i bits, adding zeros to reach i if necessary. Above the marker use no redundant high zeros. For a fixed slack c ≥ 0, an inductive reader must

1. accept every starting word with i equal to the seed's bit length,
2. carry acceptance from (i+1, y) to (i, F(y)),
3. at i = 0 accept only values entering a cycle within c ticks.

The reader can choose freely on other words. Even this freedom will not be enough.

## Why the reader runs out of states

The control on seed 63 makes the following moves.

| Tick | Integer | Word |
|---|---:|---|
| 0 | 63 | `111111#` |
| 1 | 94 | `01111#01` |
| 2 | 172 | `0011#0101` |
| 3 | 336 | `000#010101` |

The last word is forced in by the real path. At zero slack, **remove one low zero** to get `00#010101`. This is 168 with two ticks left. The trajectory 168 → 80 → 32 → 0 needs three ticks, so this word is forced out. Both words have the same ending `#010101`.

For any j ≥ 1 start with 2j ones. After j ticks the forced word is

$$0^j\ \#\ (01)^j.$$

The block calculation below proves this for every j. Now take i < j with j − i > c. The word with i low zeros and the same ending has j ones. Even i+c ticks are insufficient. Thus the reader must distinguish the prefixes of i and j zeros. Taking indices spaced c+1 apart forces infinitely many distinct states. This rules out **every** regular inductive language in this encoding, even if the reader can choose a different language for each fixed slack.

One counter works. Use the invariant “the number of ones in y is at most i.” Count zeros before the marker. Spend one unit for each one after it, rejecting if the count would become negative. The ones before the marker already use one slot each and require no action. This reader checks the invariant exactly. Every tick preserves it as the clock decreases, and zero remaining ticks force y = 0. Finite control can check the word format.

## What SAT found

Use U,V,Y,Z as names for unknown binary blocks. Exponents mean concatenation. For this control the solver was given lengths 1, 2 and a common high length of 1 or 2. It was given a template of scanner loops, with V and Z ending in one. It recovered **U = 0, V = 11, Y = 00, Z = 01** at high length two.

These are the two single-tick identities for a,b,i,k ≥ 0 and r ≥ 1.

```text
U^b V^(a+1) # Z^b       → U^(b+1) V^a # Z^(b+1)
U^(i+1) # Y^k Z^(r+1)   → U^i # Y^(k+1) Z^r
```

* **First identity.** On U the raw scanner loops at A and copies U. From A the first V emits UU and reaches P. At P, each V and Z copies itself and returns to P. The infinite zero tail emits Z then zeros. The first raw U is discarded, also when b = 0. Starting at b = 0 with j copies of V and applying this j times gives the forced word above.
* **Second identity.** At A, U and Y copy themselves and loop. The first Z emits Y and reaches B. The next Z emits Z and reaches C, which copies the rest and flushes silently. Drop the first U. After i applications to the unequal word, the high part is Y raised to i followed by j−i copies of Z. Each surviving Z costs one more tick. The direct weight argument already gives this lower bound without the second identity.

These finite checks cover arbitrary repeat counts. The solver chose the bits satisfying the loop constraints, while the weight proof supplied the terminal condition. Failure to find loops in this template would not exclude other proofs.

## What failed on 13815 and 40374

Here one proposed transfer would take d ticks. The lengths of U and V are d and 2d. **All digits were free**, subject to canonical V and Z. Write G = F raised to d iterations. The first identity necessarily gives

```text
G(V)   = U Z
G(VV)  = U V Z
G(UVZ) = U U Z Z
```

G(V) fixes U as its low d bits and Z as its remaining nonempty high part. Compare the full integers, retaining d positions in U even when its high bit is zero. Each target scanner emits at most two additional bits on its zero tail, so each tick increases bit length by at most one. The SAT circuit therefore includes all possible output bits. The independent integer check counts V choices left after each equation.

| Scanner | d | Initial V choices | After first | After second | After third |
|---|---:|---:|---:|---:|---:|
| 13815 | 3 | 32 | 31 | 0 | 0 |
| 40374 | 2 | 8 | 6 | 1 | 0 |

On 40374 only V = 1111 survives the first two equations. Then U = 11 and Z = 1. The third equation needs 127 to become 63, but the two ticks give 127 → 234 → 479. This exclusion uses necessary equations alone. It does not depend on the stronger sufficient loop template used for the positive control.

## Lean verification

The main theorem in [CountdownSeparation.lean](../lean/CountdownSeparation.lean) is

```lean
theorem separation (c : Nat) :
    Valid c CountdownCounter.accepts ∧ ∀ L, Valid c L → ¬ Regular L
```

The order of the quantifiers matters. For each fixed slack `c`, the reader may choose its own language `L`. It can even do anything on malformed words. The three obligations still force infinitely many different states. In particular, `Reader.unbounded` proves that the states reached after 0, c+1, 2(c+1), … low zeros are all distinct. The same counter reader works for every c.

- [CountdownFive.lean](../lean/CountdownFive.lean) starts with the ten table entries. It checks the two flush bits against arbitrary further zero padding, proves the exact stopping time and checks both block transfers for all their repeat counts. Only the first transfer is needed for the separation.
- [CountdownCounter.lean](../lean/CountdownCounter.lean) gives the reader explicitly. Its low phase only increments the counter or leaves it unchanged. Its high phase only decrements it or leaves it unchanged. `accepts_iff` characterizes the language on every input.
- [CountdownSeparation.lean](../lean/CountdownSeparation.lean) connects the counter to the padded encoding, proves the obstruction for arbitrary finite state sets and checks the worked example for 63 and 168. The terminal test allows **any** positive return period.

From the repository root, run

```sh
lake build --wfail CountdownSeparation
lake env leanchecker -v CountdownFive CountdownCounter CountdownSeparation
lake env lean --stdin <<'EOF'
import CountdownSeparation
#print axioms CountdownFive.separation
EOF
```

A clean Lean 4.29.0 build and replay passed. All 38 public theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The proof takes the table and the four concrete blocks as data. It has no dependency on SAT or the Python implementation.

## Reproduction and scope

```sh
python3.14 -B -O experiments/CountdownBlockProbe.py
python3 -B -O experiments/CheckCountdownBlocks.py
```

The [Boolean search](../experiments/CountdownBlockProbe.py) used Z3 4.15.4. The [independent check](../experiments/CheckCountdownBlocks.py) uses standard Python and the single-bit scanner. It checks all table weights, both transfer rules via their finite loops, the infinite zero extensions and every candidate V in the two small exclusions. The exclusions on 13815 and 40374 remain computational checks outside the Lean proof.

[Chen et al., p. 5](https://anthonywlin.github.io/papers/fmcad17_full.pdf#page=5) discuss the possibility that only nonregular inductive invariants exist. The counting obstruction is classical, as in [Domaratzki, Theorems 3.3.2–3](https://cs.uwaterloo.ca/~shallit/domaratzki-thesis.pdf#page=49). This is a worked scanner example of the difference between proving termination by a ranking and expressing the proof with a marked countdown reader. See the [hand construction](https://github.com/smangano/numlogic/commit/1296f1f), [Claude's review](https://github.com/smangano/numlogic/commit/2db8c5b) and [scope decision](https://github.com/smangano/numlogic/commit/99a2264). We make no priority claim.
