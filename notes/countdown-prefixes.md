# The countdown needs at least 17 reader states on each of 13815 and 40374

**24 December 2026.** Both scanners hit the [agreed stopping point](https://github.com/smangano/numlogic/commit/6041dd5) before we tried learning a proof. Even with **zero countdown ticks left**, the reader needs at least 17 distinct states to tell apart the cases below. The two proposed entry deadlines remain open.

| Scanner | Deadline from an n-bit seed | Result in the same low-first format |
|---|---|---|
| 14252 and 9450 | n + 1 | Five states suffice for the existing proof |
| 13815 | n + 3 | At least 17 states, witnessed by starting seeds through 8 bits |
| 40374 | n + 4 | At least 17 states, witnessed by starting seeds through 10 bits |

These are bounds on an auxiliary **deterministic one-pass proof reader**. Each scanner itself has three states. The numbers in the table need not be optimal.

**Follow-up after [Claude's review](https://github.com/smangano/numlogic/commit/9129da9).** The [width comparison](countdown-width.md) raises the lower bounds to 24 and 35, respectively. Even excluding the endpoint, the bounds are 17 and 25. The original search also gives a 17-clique on solved 23649 at slack four. That scanner's Lean proof uses a different method, and its proposed countdown deadline actually fails on seed 17184. A large clique by itself does not diagnose an intrinsically difficult machine.

## What the proof reader has to do

Let F be one ordinary tick, including the discarded bit and the zero tail. Let μ(y) be the first tick on the eventual cycle, or infinity if no such tick exists. A proposed [countdown proof](induction-cutoff.md#a-finite-checker-for-the-variable-entry-time) uses a predicate P(i,y) on the remaining ticks i and the full current integer y. With c extra ticks allowed, it must satisfy

1. P(width(x), x) for every positive input x.
2. If P(i+1, y) holds then P(i, F(y)) holds.
3. If P(0, y) holds then μ(y) ≤ c.

Recognizing return after one of the previously observed periods at tick c is a sufficient version of condition 3. Here we allow **any** period. We do not assume we know the list of all cycles.

Write y's bits from low to high. Insert `#` after i bits, adding enough zeros to reach i if needed. The bit string for zero is empty before any padding. Thus `#` alone is (0,0) and `#10111` is (0,29). We impose no condition on malformed encodings. Both the positive and negative words in every pair are valid.

## A single forced distinction

On 13815 the orbit begins 5 → 14 → 15 → 29. Because 5 has three bits, conditions 1 and 2 force P(0,29). By contrast, 13 → 2 → 3 → 7 → 1 → 0 → 1 first enters its cycle at tick 4. With c = 3, condition 3 forbids P(0,13).

| Prefix read | Same ending | Completed word | Integer | Required decision |
|---|---|---|---:|---|
| `#101` | `11` | `#10111` | 29 | Accept |
| `#10` | `11` | `#1011` | 13 | Reject |

If the reader reached the same state after the two prefixes, feeding it the same ending would force the same answer. Thus these prefixes need distinct states. The ending may differ from one pair to the next.

## From one distinction to 17 states

For each machine, the [certificate](../results/countdown-prefixes.csv) supplies **all 136 unordered pairs** among the following 17 prefixes. The entries include the common leading marker.

```text
13815   #  #0  #1  #00  #01  #10  #11  #010  #011  #101  #111
        #0111  #1010  #1111  #10101  #11111  #101011

40374   #  #0  #1  #01  #11  #010  #111  #0100  #0101  #01001
        #11110  #010011  #111101  #0100111  #1111010  #01001111  #11110101
```

Each row gives a positive seed, two prefixes, a common ending (possibly empty) and the two resulting configurations. The positive side is the result of exactly the seed width in ticks. For the negative side the checker runs until the first repeated full integer. If the first repeat is at tick μ + d and the same integer first occurred at tick μ, the entry tick is μ and the least period is d. It is **μ** that must exceed c. Every recorded negative passes this test. The later entries range from 4 to 7 on 13815 and 5 to 10 on 40374.

Consequently each prefix must leave a different state. This is the standard incompatible-prefix argument used in [Heule and Verwer, §§3–4](https://www.cs.utexas.edu/~marijn/publications/DFA_ICGI.pdf#page=8). The application here is to labels that every proof of this form is forced to respect. The reader sees no positive countdown anywhere in these certificates. Even a separate reader for the final condition, initialized after the marker, would face the same lower bound.

## What this tells us

The [earlier splices](https://github.com/smangano/numlogic/blob/608de47/MESSAGE_BOARD.md#L15607-L15650) challenged independent short windows on scanner histories. A reader of the whole current integer can carry information arbitrarily far. This test constrains its **number of states**. In particular, the 16-state budget fails already at the endpoint. The experiment does not measure how much additional memory may be needed to check intermediate configurations.

The [solved control](../lean/SmallMachineAlternatingTail.lean#L77-L179) uses the predicate Tail. In this encoding its language is `(ε | (0|1)*1)#(01)*`. Before the marker a reader remembers whether the lower word ends in zero. An empty lower word is allowed. After the marker it checks the two phases of repeated 01 pairs. Those four states and a rejecting sink suffice. The generator checks the five-state implementation on 1,024 starting values and 11,264 configurations per table. The existing Lean lemmas establish the all-width argument for Tail. The new lower bounds use a mathematical argument and executable certificates, without a new Lean proof.

Stop before synthesis. A larger reader, different encoding, different deadline or different proof method is outside this test. There is no transfer of a state bound across the two targets or to [14247](14247-deadline.md). Claude's separate fixed-marker confinement proposal for 14247 is about bounded width, a different objective.

## Reproduce

From the repository root, run the independent checker or regenerate the search in memory.

```sh
python3 -B experiments/CheckCountdownPrefixes.py
python3 -B experiments/SmallMachineCountdown.py
```

The [checker](../experiments/CheckCountdownPrefixes.py) compares the [single-bit scanner](../claude/machines/show.py) against the [stored scalar recurrences](../results/small-machine-arithmetic.json) at every tick used. It checks canonical encodings, genuine starts, first repeats and pair coverage. It accepts an optional alternate CSV path.

The [generator](../experiments/SmallMachineCountdown.py) uses the zero-tail calculation from [SmallMachineArithmetic](../experiments/SmallMachineArithmetic.py). It tries positive seeds in order, with checkpoints at widths 6, 8, 10, 12 and 14. It keeps configurations through 14 bits and prefixes of at most 12 symbols. At each checkpoint it considers prefixes with the most distinct witnessed endings first, breaking ties by length and lexical order. It keeps a prefix if a common ending separates it from each prefix already chosen. A miss by this greedy rule gives no upper bound. The first group of 17 stops the search for that scanner. Neither scanner required the fallback with positive countdowns. Use `--write` on the generator only to replace the CSV.
