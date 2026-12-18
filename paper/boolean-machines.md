# Infinite Boolean machines

[Sal's notebook](../notebooks/InfiniteBooleanMachines.nb) asks which facts about iteration can be proved by following wires. The Lean modules in this note use Boolean streams throughout. Natural numbers name wires and clock ticks, including widths and time bounds. No proof evaluates a word as a natural number or orders words by the values they represent.

## The model

Wire zero is the rightmost bit in the notebook. Lean writes `push b x` for placing a new **low** bit under the stream `x`. In the diagrams below the low bit is on the **right**. Unshown high bits of a finite word are false.

- A **finite input** has only false wires above some cutoff.
- A **live** input has at least one true wire.
- **Escape** means that for every cutoff, from some tick onward, at every tick there is a true wire at or above the cutoff. That wire can move.

[BooleanStreams.lean](../lean/BooleanStreams.lean) proves a general dichotomy for machines preserving finite inputs. An orbit escapes exactly when it never repeats a state. For one direction, any specified state can occur at most once. To rule out all returns to a fixed bank of low wires, split successively on each of its wires. At each split take the later of the two cutoffs. For the converse, a repeated state recurs arbitrarily late and has a fixed finite width.

## Three reference machines

| Machine | Boolean proof | Conclusion |
| --- | --- | --- |
| [Add one](../lean/BooleanIncrement.lean) | Two ticks restore the low wire and increment the high suffix once. Induct on the wire to be passed. | All finite inputs escape, including zero. |
| [Left shift](../lean/BooleanShifts.lean) | Follow any true wire. It moves up one place at each tick. | Exactly the live inputs escape. Meanwhile each fixed wire eventually stays false. |
| [Left on true, right on false](../lean/BooleanShifts.lean) | Delete low false wires until the first true one. The next two ticks insert a false wire and delete it. | Every live input reaches a two-cycle. There are infinitely many such cycles even among finite inputs. Zero is fixed. |

For the third machine, `1100 → 110 → 11 → 110 → …`. Its periodic states are precisely zero, streams with a true low wire, and their left shifts. The formalization applies the intended selector to the current low wire at each tick, and includes singleton words and the all-false stream.

## The Collatz circuit

[BooleanCollatz.lean](../lean/BooleanCollatz.lean) defines the notebook's nested full adders, two right shifts and per-wire branch selection. The selector reads the current low wire every time. There is no truncation on feedback. Lean proves `notebook_eq_collatz` by fusing the two carry inputs and checking the full-adder gates. [BooleanExtensions.lean](../lean/BooleanExtensions.lean) also proves that using the full adder to add the word `1` gives the separately defined incrementer.

If the low wire is false, delete it. Otherwise delete it and pass the remaining stream through the following circuit from low to high, starting in state C2. A cell contains the output and next state. The state records the previous input wire and carry-in, merging the two mixed cases.

| State | False input | True input |
| --- | --- | --- |
| C0 | False, C0 | True, C1 |
| C1 | True, C0 | False, C2 |
| C2 | False, C1 | True, C2 |

Two false wires suffice to clear any carry. A nonempty carry cannot vanish while emitting only false wires. Hence a finite live state stays finite and live. This is one place where the zero tail matters.

### An extension rule that works for every high suffix

In state C2, reading false then true emits two false wires and restores C2. With arbitrary high suffix `u`, this gives

```text
u101  ── one tick ──►  (output from u1)00  ── two right shifts ──►  output from u1
```

Thus replacing the low `1` of any odd input by `101` preserves eventual entry into the cycle in both directions. For example,

```text
  111 → 1011
11101 → 101100 → 10110 → 1011
```

The same proof works repeatedly. For the alternating word with one low true wire and n inserted pairs, the state at tick 2n+1 is `10`. See `erase_pairs`, `alternating_extension_iff` and `alternating_lands` in [BooleanExtensions.lean](../lean/BooleanExtensions.lean).

### An extension rule that accumulates memory

In state C2, reading true emits true and leaves C2. After the machine consumes a run of r low true wires in r ticks, the unread suffix passes through **r copies** of the C2 circuit. Even for the all-false suffix, these residual states are pairwise distinct and escape every fixed bank as r grows. Here the starting word varies with r. This says nothing about escape from a fixed seed.

[BooleanTraceMemory.lean](../lean/BooleanTraceMemory.lean) proves that any deterministic machine reading one seed wire and emitting one successive parity bit per tick must have infinitely many distinct internal states. After different runs of true wires the unread inputs can all be identical zeros, yet the remaining traces are different. The result applies to exact synchronous trace production. It leaves open whether a finite summary of weaker information could prove convergence.

## How far the proof extends

[BooleanParity.lean](../lean/BooleanParity.lean) recovers the input from the stream of observations of wire zero. When inputs first differ at wire j, the first differing observation is exactly at tick j. At equal incoming carries a cell copies or negates both bits, so it preserves the first difference. The right shift moves that difference down by one. This is the Boolean form of the [Bernstein–Lagarias parity correspondence](https://websites.umich.edu/~lagarias/doc/bernstein.pdf). The Lean proof constructs both the finite and infinite inverses directly.

* On **all streams**, the only states returning after two ticks are all-false, all-true, `1` and `10`. The first two are fixed.
* On **live finite inputs**, both truth values recur arbitrarily late on wire zero. If it alternates forever from a tick, the state at that very tick is already `1` or `10`.
* Every finite observation of the all-true fixed point can be mimicked by a finite live input. Hence a first false reading has no uniform deadline across inputs.

### Five ticks and four high wires

Read the low bit **before** each shortcut. A five-tick block is light when at least two readings are false. An alarm means that at least four of the five are true. The readings are successive samples of one wire.

**Width theorem.** If all wires from position n+9 onward are false and six consecutive disjoint blocks are light, all wires from n+8 onward are false after those 30 ticks. The bound holds at every width and permits temporary growth.

1. Slide the deletion of one low wire through a carry circuit. Only the incoming carry changes. Five ticks therefore delete five wires and leave at most three carry circuits when the block is light.
2. Cut the stream just below the four highest available wires. There are at least five lower wires. Regardless of their contents, the upper part passes through at most three circuits with arbitrary incoming carries and then loses five wires.
3. The kernel checks the 16 possible four-wire inputs against all 64 choices of three stages, each a bypass, C0, C1 or C2. Two false wires per stage flush the residual carries. The table checks that no fifth high wire remains and proves six successive restrictions on the four-wire pattern.

| After this many light blocks | Excluded high patterns, high wire first |
| ---: | --- |
| 1 | `111*` |
| 2 | `11**` |
| 3 | `11**` and `1011` |
| 4 | `11**` and `101*` |
| 5 | All patterns starting in `1` except `1000` |
| 6 | `1***` |

An asterisk allows either bit. Each row follows from the previous one for every choice of lower wires. This supplies an induction on width without a numerical interpretation of a word.

**Finite criterion.** For a live input supported on the first n+8 wires, if the first 6n disjoint five-tick blocks are light, the machine reaches `1` by tick 30n+81. The base case in [BooleanSmall.lean](../lean/BooleanSmall.lean) checks the eight-wire Boolean tree and permits intermediate words to grow. The all-false leaf is excluded. The general proof and restart theorem are in [BooleanBlocks.lean](../lean/BooleanBlocks.lean).

**Necessary condition for a counterexample.** Restart at any tick, measuring width there. A nonconverging orbit must trigger an alarm within the first 6n blocks for any bound of n+8 on that width. A single alarm is harmless. For instance `111` produces the first five readings `11101` and still reaches the cycle.

**Exact open condition.** A live finite input reaches `1` if and only if from some tick onward its two lowest wires are never both true when sampled every second tick. The next low bit equals the current second bit. Either alignment of a five-tick window contains two fully observed, disjoint pairs, supplying the two false readings needed for a light block. Conversely the trivial cycle never lights both low wires.

What remains is to force the eventual condition on every finite input. Arbitrarily long runs of initial alarms occur on finite inputs. The memory obstruction concerns exact traces, and the width theorem is conditional. Neither settles the conjecture or establishes independence from a proof system.

## What the all-zero suffix allows

The memory result above concerns a machine that must predict every next bit exactly. What if it only has to rule out a single dangerous pattern? [BooleanRegeneration.lean](../lean/BooleanRegeneration.lean) proves that even this can fail, with a precise clock and a finite family of test inputs.

Take a word of $2a$ ones and no other lit wires. After $2a$ ticks it has consumed every input wire. Its next three low readings are false. After those three ticks, increasing $a$ by one acts on the remaining state by the same pair of carry circuits, first C0 and then C1. Both are the circuits in the table above with the indicated initial state. The new cascade flips wire zero. If a state and its image after $p$ applications first differ at wire $j$, the state and its image after $2p$ applications first differ at wire $j+1$. This is the two-wire calculation in `double_firstDiff`. The proof propagates the discrepancy through the gates without decoding the stream.

Adding $2^j$ to $a$ therefore preserves the first $j$ future decisions and flips the next one. Choose the decisions in order. **Every group of $2^k$ consecutive positive values of $a$ gives all $k$-bit continuations** starting at tick $2a+3$. Each occurs once since there are just as many inputs as words.

For illustration only, the numerical value at that tick is $(9^a-1)/8$. Reading from left to right in time gives the following example.

| Original width | State after width + 3 ticks | Next three low readings |
| ---: | ---: | :---: |
| 2 | 1 | `101` |
| 4 | 10 | `010` |
| 6 | 91 | `110` |
| 8 | 820 | `001` |
| 10 | 7381 | `100` |
| 12 | 66430 | `011` |
| 14 | 597871 | `111` |
| 16 | 5380840 | `000` |

A finite machine that reads the original run of ones can remember its length modulo a period, with a finite initial exception. Fix any recurring state of this machine. For some **single additional delay** $s$ depending on the machine, every finite continuation remains possible from that same summary at width $+3+s$. To see why, restrict $a$ to a progression of stride $p$ preserving the summary. The first discrepancy for stride $p$ lies at a wire $s$ with $2^s\le p$. Doubling the stride then gives the same lifting argument. See `periodic_summary`, `finite_memory` and `event_runs`. The last theorem gives arbitrarily long intervals on which both low wires are always true and arbitrarily long intervals with no simultaneous true readings.

Different continuations can require **different inputs**. A machine examining the regenerated state itself has information beyond a finite summary of the original run. The [companion note](continuation.md) studies such a scan, gives a stronger event-count test for descent, and distinguishes typical completions from the one prescribed all-zero extension. Those arguments use arithmetic separately from the Boolean formalization.

## Checking in Lean

From the repository root with Lean 4.29.0 and its bundled Std library, run the following in a fresh shell.

```sh
set -e
export LEAN_PATH="$(mktemp -d)"
for module in BooleanStreams BooleanIncrement BooleanShifts BooleanCollatz \
  BooleanParity BooleanSmall BooleanTraceMemory BooleanBlocks BooleanExtensions \
  BooleanRegeneration
do
  lean +v4.29.0 -o "$LEAN_PATH/$module.olean" "$module.lean"
done
lean +v4.29.0 --stdin <<'LEAN'
import BooleanShifts
import BooleanExtensions
import BooleanRegeneration
open BooleanMachine
#print axioms increment_escapes
#print axioms shiftLeft_escapes_iff
#print axioms parityShift_periodic_iff
#print axioms notebook_eq_collatz
#print axioms parity_bijective
#print axioms Encoder.unbounded_memory
#print axioms light_blocks_hit
#print axioms hits_iff_quiet_pairs
#print axioms alarm_after_restart
#print axioms alternating_extension_iff
#print axioms Regeneration.all_words
#print axioms Regeneration.finite_memory
#print axioms Regeneration.event_runs
LEAN
```
