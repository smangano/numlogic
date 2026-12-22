# M11 · Weighted words

[Milestone](milestones/M11-referee.md) · [Producer](oel/weighted.py) · [Lean referee](oel/weighted_kernel.py) · [Tests](tests/test_weighted.py)

This is a reimplementation of the generic part of [Claude's credit-table construction](../claude/machines/cost.py#L67-L159) with [the existing proof of bounded width](../lean/SmallMachineCost.lean#L193-L253). The proposal supplies the prices and timing. The producer gets only these parameters and the six transition rows. Neither component imports the original Python program or certificate catalogue.

## Measurement

An example proposal for ordinary bit length is

```json
{"weights":[1],"first":[],"last":[],"delay":0,"gap":1,"extra":0}
```

Let $m$ be the length of the weight table. Start at state 1 when `first` is present and at $m$ otherwise. Read the shortest word low bit first. On bit $b$ from state $s$, put $v=2s+b$ and $i=v\bmod m$.

1. Pay `weights[i]`. Add `first[i]` if $m\le v<2m$.
2. Move to $v$ if $v<m$, otherwise to $m+i$.
3. Once the whole word is read, add `last[s % m]` using the final state. This applies even to zero, whose word is empty.

Empty adjustments contribute zero. A nonempty `first` also changes the start state, so an all-zero table can differ from an empty one. Every bit costs at least one unit. The resulting score $R(x)$ bounds bit length. Zero weights are rejected before Lean's lower clamp could change a proposed measurement.

In M11, $m$ is a power of two from 1 to 32. Each adjustment is empty or has length $m$, with `first` empty for $m=1$. Charges range from 0 to 1024 subject to the positive base weights. Delay $j$ ranges from 0 to 4, gap $k$ from 1 to 4 and extra $n$ from 0 to 3.

## Evidence and conclusion

Two stacks of scanner states track the iterates $y=F^j(x)$ and $z=F^k(y)$. The producer enumerates each low prefix of length $j+k$. The cost of the first $k$ bits of $y$ pays for starting the comparison of the two stacks. It propagates the least available credit over all paths to each node.

* `bad` lists first-stack states that cannot emit an all-zero suffix. Lean checks positivity on zero and closure along every zero emission.
* Each row of `nodes` is `[a,b,x,z,skip,credit]`. The two stacks are followed by two cost states, a remaining delay before the final wire is eligible and the available credit. For either input bit, the successor credit plus the later bit charge must be at most the current credit plus the earlier charge. Lean also checks every initial credit, the cost of padding and the final suffix when the earlier number ends.
* The resulting inequality is $R(z)\le R(y)$ whenever $y\ge 2^{k+n}$. The finite range below this threshold has bounded image. Bounding each time class modulo $k$ gives finitely many possible values on each orbit. Every orbit therefore repeats.
* `small` reports whether **every** $y$ below the threshold also satisfies the inequality. Lean checks the exact Boolean verdict. When true, it proves the inequality for all seeds without the threshold. When false, some small value increases in cost. Such a value might be unreachable after $j$ ticks.

The bounds are 1,024 nodes, 100,000 worklist removals and nonnegative credits below $2^{31}$. Failure to find sufficient credit leaves the claim open. A bad table does not refute the scanner's eventual repetition.

## Replay boundary

The referee encodes each validated row as twice its destination plus its output bit, in increasing base-six place order. It writes only validated natural numbers and lists into a fixed Lean proof. The theorem concludes `SmallMachineBound.Cycles` for that exact table. Standalone replay builds from scratch with the repository pin, Lean 4.29.0. The bridge checks SHA-256 hashes of the following sources before compilation.

| Module | Admitted material |
|---|---|
| [SmallMachineSlow](../lean/SmallMachineSlow.lean#L1-L90) | Lines 1–90 and the namespace terminator. This excludes the example proofs. |
| [SmallMachineBound](../lean/SmallMachineBound.lean) | Finite bounds and repetition |
| [SmallMachinePump](../lean/SmallMachinePump.lean) | Generic scanner identities including addition of iteration counts |
| [SmallMachineGrowth](../lean/SmallMachineGrowth.lean) | Scanner stacks and splitting |
| [SmallMachineCost](../lean/SmallMachineCost.lean) | Word cost, credit obligations and repetition theorem |

The private build directory starts empty. The only other imports are the pinned Lean distribution. The compiler uses one thread, an 8 GiB memory cap and warnings as errors. Each subprocess has a 120-second wall limit. Proofs use `decide +kernel`. Axiom reports may list only `propext`, `Classical.choice` and `Quot.sound`. The referee requires a successful `leanchecker -v` replay of every listed module and the generated claim. Toolchain, dependency and resource errors stop verification.

From this directory, run the weighted controls with

```sh
python3 -B -m unittest discover -s tests -p test_weighted.py
```

One test uses a scanner that sends every input to 1. Ordinary width increases at zero. Lean still proves eventual repetition, rejects an inflated initial credit and rejects the false assertion that all small costs are nonincreasing.

## Generic prebuild for M12 calibration

The trusted calibration launcher may compile and replay the five modules above once before timing slots. It keeps only their read-only object handles after deleting the private build directory. It reports the SHA-256 digest of the concatenated binary SHA-256 digests of the five objects in table order. This identifies the bytes checked in that run. The launcher supplies the handles and digest to its workers separately from any proposed proof. No scanner, claim or past result enters the prebuild.

Each new proof still starts in an empty directory. The checker verifies the toolchain pin, source hashes and object digest before importing copies of the five objects, compiling the new claim, auditing its axioms and replaying that claim with `leanchecker`. The final standalone audit repeats the entire cold check. [Tests](tests/test_prebuild.py) exercise subprocess transfer, damaged bindings and rejection of a false claim after a successful one.
