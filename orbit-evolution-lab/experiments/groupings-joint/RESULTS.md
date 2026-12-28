# Four readers still allow one bit of growth every four ticks

**The maximum cycle mean of the joint graph is exactly 1/4.** The stronger
test requires one actual integer to realize each transition simultaneously
in the four public readers. The search stopped at input 28. Two pairs of
integers explain why the readers cannot certify a smaller rate together.

## The four ticks

Each reader assigns a group number to an integer. The columns below give
all four numbers in order of reader size (14, 27, 29, 42 states).

| Actual tick | Width in bits | Gain | Source groups | Destination groups |
|---|---|---:|---|---|
| 2 → 7 | 2 → 3 | +1 | (2,2,2,2) | (6,4,4,5) |
| 7 → 14 | 3 → 4 | +1 | (6,4,4,5) | (1,1,1,7) |
| 28 → 58 | 5 → 6 | +1 | (1,1,1,7) | (4,3,7,3) |
| 12 → 2 | 4 → 2 | −2 | (4,3,7,3) | (2,2,2,2) |

The destination groups in every row match the source groups in the next
row, including the return to the top. The integers match at only two
of the four joins.

```text
12  →  2  →  7  →  14    ≡    28  →  58    ≡    12
         actual ticks              tick
```

An arrow is an actual 1494 transition. The symbol ≡ means only that all
four readers give identical labels. **14 and 28** share one label tuple.
**58 and 12** share another. The graph can switch representatives at
both joins. The four actual ticks contribute a net gain of one bit. A
single orbit has no permission to make either switch.

## What Lean establishes

- [JointReaders.lean](JointReaders.lean) constructs the tuple from the
  four unchanged public reader definitions. [JointResult.lean](JointResult.lean)
  checks the table by kernel reduction, including the gains and equality in
  all four price inequalities. The proof does not import the search.
- **Upper bound.** Project any joint transition onto the first reader.
  Its certified prices bound every cycle by 1/4, including cycles through
  groups the search never visited.
- **Lower bound.** For a proposed rate $a/b$ with $b>0$, give an edge with
  gain $m$ weight $bm-a$. The four rows form a closed walk of weight
  $b-4a$. If every closed walk has nonpositive weight, then $b\le 4a$.
  Consequently no integer price function on these tuples can certify a
  smaller rate. See [the generic lemmas](../../../lean/OELGroupingJoint.lean)
  and the concrete theorems `upper`, `lower` and `no_improvement`.

This is an exact result for these four readers using one-tick transitions.
It supplies no lower bound on the growth rate of an actual orbit.

## Run and verification

The [design and input hashes](DESIGN.md) were [committed before the run](https://github.com/smangano/numlogic/commit/c5b2d29).
[Search.lean](Search.lean) tried inputs in increasing order starting
at zero. A new edge was retained only when all four price inequalities
were equalities. On each insertion it looked for a path back to the
source. Input 28 closed the first cycle after 29 inputs and nine distinct
tight edges. The search command took about seven seconds including
loading and checking the public proofs, well within the one-hour cap.
It stopped in the first batch. No larger-width traversal was needed.

From the repository root run

```sh
bash orbit-evolution-lab/experiments/groupings-joint/replay.sh
```

The default replay checks the four Git blobs, gives their identical Lean
namespaces distinct names in temporary copies, and runs Lean and
`leanchecker` on the proof. The reported joint theorems use only
`propext` and `Quot.sound`. To reproduce the witness search separately,
append `search` to the command. Its first batch has a 4,096-input limit.
An unsuccessful batch would be inconclusive.

**Stop decision.** No further readers or longer windows. This was a
hand-selected test, outside the blind evaluation. All 91 historical
patterns remain sealed. No membership query, reconstruction or audit
was performed.
