# Can an incomplete teacher help a machine learn a proof?

**24 December 2026.** Yes, on two known examples. Starting with an empty observation table except for the empty word, the learner constructed a five-state proof for each scanner. It received the scanner rules, the word format and the theorem to prove. It received no hand invariant, state count, sample orbit or list of alternating patterns.

For an integer x ≥ 0 of bit length n (zero for x = 0), both readers prove

$$F^{n+3}(x) = F^{n+1}(x).$$

After n + 1 ticks the orbit has period dividing two. We chose these controls because the [existing Lean proof](../lean/SmallMachineAlternatingTail.lean#L77-L179) uses the same countdown. This is a retrospective test of automated proof discovery. The theorem and the learning algorithm were already known.

| Scanner | SAT calls | Closure cores | Single-word corrections | Implication corrections | Final states |
|---|---:|---:|---:|---:|---:|
| 14252 | 8 | 3 | 3 | 1 | 5 |
| 9450 | 10 | 4 | 3 | 2 | 5 |

## The feedback that changed the answer

Read bits from low to high. Put `#` after i bits to say that i ticks remain, padding up to the marker if necessary. Everything above the marker must be empty or end in a one. Thus `#` represents zero with no ticks left.

On **9450**, the learner's seven-state candidate made the following choices.

| Word | Remaining ticks | Value | Candidate | Teacher's individual label |
|---|---:|---:|---|---|
| `10#01` | 2 | 9 | Accept | Unknown |
| `0#1101` | 1 | 22 | Reject | Unknown |

The scanner sends 9 to 22 in one tick. A proof accepting the first word must accept the second. The teacher returned the pair as a counterexample. Either rejecting the first or accepting the second could repair that particular mistake. The learner added the suffixes of both words and enforced the implication. Its next candidate had five states, rejected both words and passed every check.

The [saved run](../results/inductive-countdown.json) includes each rejected candidate, the corresponding counterexample, and each prefix expansion. In the last table for 9450, 52 of 277 distinct words lacked individual labels. Of 39 implications, 28 connected two such words. This demonstrates the use of relational feedback. It does not establish that every other learning method would fail.

## What did it learn?

The [post-learning comparison](../experiments/CheckInductiveCountdown.py) checks the following descriptions by finite product on **every** word. In both readers the bits above the marker are zero or more copies of `01`.

| Scanner | Permitted low part before the marker |
|---|---|
| 9450 | Empty or ends in a one, exactly the hand proof |
| 14252 | The same low part followed by any even number of zeros |

The shortest difference is `00#`. With two ticks remaining the 14252 reader admits zero. One tick takes it to 1 with one remaining, then to 0 with none. In general these extra configurations are safe for induction even though the hand proof never needs them. The extra freedom is expected in invariant learning, as [Jacquot explains on p. 10](https://www.lrde.epita.fr/dload-new/techreps/2024-07-01.techrep.juliette-jacquot.pdf#page=10). The conclusion for starting seeds is unchanged.

## What the learner and teacher actually do

The [learner](../experiments/LearnInductiveCountdown.py) implements the all-suffix version of [Stan, Pommellet and Jacquot, §§3–5 and Appendix A, Figure 2](https://arxiv.org/pdf/2602.21073#page=20). Compare their [counterexample loop](https://gitlab.lre.epita.fr/aa/string-chc-lib/-/blob/95df4c08f7d138e4029a43c078cde764acede568/src/linda_sat.py#L609-661) and [core handling](https://gitlab.lre.epita.fr/aa/string-chc-lib/-/blob/95df4c08f7d138e4029a43c078cde764acede568/src/linda_encoding.py#L387-417). Our implementation rebuilds a Boolean problem in Z3 each round. We use all suffixes of counterexamples and omit the optional shorter-interval and rectangle optimizations.

1. Start with the empty prefix and suffix. Share a single membership variable across all cells spelling the same unknown word.
2. Enforce every one-tick implication whose endpoints occur in the table. We include implications with a known endpoint, so a forced label can propagate. With no hint words the teacher labels initial words positive, malformed words and failed terminal tests negative, and leaves the rest open.
3. Ask SAT to choose a prefix-closed set of state representatives and deterministic transitions consistent with the observed suffixes. If impossible, extract a conflicting set of closure requirements and add the missing successor prefixes.
4. For a candidate, search for a mislabeled word or a violated implication. Add all suffixes of the offending word or words and solve again. Accept only when all checks pass. There is no state cutoff. The [control protocol](https://github.com/smangano/numlogic/commit/4da8839) allows 60 seconds per machine, with timeout inconclusive.

The paper's regular model checking example preserves word length. The [teacher here](../experiments/CountdownTeacher.py) allows the scanner to change the integer's width. It verifies three obligations for a proposed set P.

* **Initialization and syntax.** Every start P(width(x), x) is accepted, including zero. Reject malformed words. A finite product tracks the reader and the position of the marker relative to the last one.
* **Induction.** P(i + 1, y) implies P(i, F(y)). Run the scanner and two copies of the reader. Discard the first output bit, then the markers align. Preserve every low output bit. Above the marker, remember the output reader's state just after its most recent one, or just after the marker if none. Process the remaining output from the infinite zero extension. The remembered state trims exactly the redundant high zeros.
* **Return.** At P(0, y) compare F(y) and F³(y) as bit streams. Cascade three scanners, each discarding its first output. Delay the first stream by two bits for comparison with the third. A difference persists as a failure flag. After the supplied bits, run zeros until a difference or a repeated pipeline state settles the infinite tail.

Each product has finitely many states. A repeated state needs no further search because it has exactly the same possible continuations. Starting at width n and applying induction n times proves the displayed equality. The separate checker also exploits that both scanners copy every input one, so it can handle canonical output endings without the teacher's snapshot construction.

## Reproduce

Run from the project root. The first two commands require only Python. The learning command used Python 3.14 with the Z3 4.15.4 Python bindings.

```sh
python3 -B -O experiments/CheckInductiveCountdown.py
python3 -B -O experiments/TestInductiveCountdown.py
python3.14 -B experiments/LearnInductiveCountdown.py --replay
```

The checker reads only the final machines. The tests replay the rejected candidates and cross-check streaming comparison against ordinary ticks. Omit `--replay` for a fresh run without requiring the exact solver choices. Use `--write` to replace the saved run. Equivalent solutions can vary across solver versions.

The results are executable checks. No new Lean theorem, minimality claim or success on the open scanners follows. The [earlier prefix test](https://github.com/smangano/numlogic/pull/60) measured a proof-size lower bound in a related encoding that left malformed words unconstrained. It did not run a learner.
