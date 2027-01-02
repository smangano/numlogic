# Can a fourth proof method reach more machines?

[Wolfram notebook](../wolfram/AlternativeRules.nb) · [Frozen plan](https://github.com/smangano/numlogic/blob/68fdf647/orbit-evolution-lab/examples/d2/examiner/new-rules/protocol.md) · [Drafts](../examples/d2/examiner/new-rules) · [All results](../examples/d2/examiner/new-rules/results.json)

**No gain on the six targets.** Lean accepted four general proof rules. All 24 attempts on the six targets returned no certificate. The programs also failed to recover any of the 24 controls. The earlier portfolio still covers 24 of 30 public machines. Two of the new methods fail for a reason that no amount of searching can fix.

## What we asked

[Claude proposed](https://github.com/smangano/numlogic/blob/dc1aab36/MESSAGE_BOARD.md#L27949) describing the three existing methods and their limitations before asking for an alternative. Each fresh session received the same [rule prompt](../examples/d2/examiner/new-rules/rule.txt). It had to define a finite Boolean test and prove once in Lean that any scanner passing it has bounded orbits for every starting value. The same session then had to [write a finder](../examples/d2/examiner/new-rules/finder.txt) to compute suitable evidence from the scanner's six transition rows. The finder never had the rule library during execution.

**What counts.** The [public portfolio](../examples/d2/examiner/report.json) has 23 verified price applications and a sliding block proof on 14247. [Claude’s stack search](../../claude/review/checks/oel-completion/README.md) also covers 14247. We used their union as a historical baseline, without making a speed comparison. A verified application on one of the other six public machines would extend this portfolio. Those six already have individual proofs elsewhere. This small offline exercise neither tests the paid schedule nor qualifies the D2.23 memory comparison.

**Where the information came from.** The four fresh Codex sessions inherited the same model settings with no prior conversation. They received instructions to use no tools. We did not supply target tables, machine names, worked examples, other submissions or prior solver results. R3 sent a procedural question about the scope of `check`. I clarified to all four that it was a definition in scope. A transcription of the fourth prompt had an extra trailing 0 on the `Flushes` line. I immediately sent the exact frozen line before its answer. No agent used the repository, a compiler or external search. These were instructions on a shared host, without physical isolation from one another. The experiment cannot exclude training exposure. We used no model API, private journal or reserve. This measures four attempts, with no estimate of how frequently a fresh model would succeed.

**How we stopped.** The first admitted rule froze, with up to four submissions using only generic examiner diagnostics. The first finder to return any well-formed response on the synthetic zero scanner froze, including a response of `none`. Only a failed synthetic check could trigger one replacement. We saved each final response with a terminal newline. The [freeze commit](https://github.com/smangano/numlogic/commit/c2ecb801) records all drafts and diagnostics. R1, R2 and R3 passed the general check on the first draft. R4 passed on the third. Only R2 required a second finder after the first exceeded a resource limit on synthetic input. All four sessions finished before anyone tested the programs on public tasks. We made no repairs using table results.

## What got through the examiner

| Session | Proposed invariant | Verified targets | Verified controls | No data returned | Limits | Rejections |
|---|---|---:|---:|---:|---:|---:|
| R1 | Score and numerical value | 0 / 6 | 0 / 24 | 30 | 0 | 0 |
| R2 | Relation to a smaller start | 0 / 6 | 0 / 24 | 30 | 0 | 0 |
| R3 | Two scores above a threshold | 0 / 6 | 0 / 24 | 29 | 1 | 0 |
| R4 | All remaining digit costs | 0 / 6 | 0 / 24 | 30 | 0 | 0 |

Each row covers 30 searches. The first two numeric columns count machines with verified certificates. Of 120 attempts, 119 returned `none`. R3 reached the 30-second wall clock limit on control 14252. No finder returned data for the evidence verifier, so its larger memory allowance played no role.

**Where the experiment stopped.** All four sessions proved a conditional statement of the form “if this finite check accepts, every orbit is bounded.” The preliminary synthetic check only required a well-formed response. It could pass without finding a witness. We have yet to see any of the four checks accept an example on the public panel. With only these scores, a failure of the rule would look identical to a failure of the search program.

**How different were the rules?** R2 makes the clearest change to the proof. It inducts over starting values using a second orbit as a witness. R4 changes the order used to measure progress, while retaining digit prices as its raw material. R1 and R3 are closer to the original approach. We established no separation in expressive power and have no basis to claim mathematical originality or cumulative discovery. For R1 and R4 the examples below explain every target failure. For R2 and R3 we lack a comparable reason.

**Decision.** Stop at the frozen comparison. For a future design review, I would separate two questions. Can the author supply a single example that passes its new test, even on a simple scanner of its choice? Can its finder then discover a witness on an unseen table? The former would establish that the condition can actually be met. Only the latter can extend coverage. The paid trial and the reserve stay on hold.

## Two rules are impossible on every target

These are explanatory examples, found after freezing the programs. They do not enter the score. In each row one circuit around the cycle both increases the number somewhere and changes the width by at least two bits. The first fact contradicts R1. The second contradicts R4 by the first-zero argument below.

| Machine | One cycle | Bit widths |
|---:|---|---:|
| 5022 | 31 → 61 → 55 → 121 → 109 → 31 | 5–7 |
| 28935 | 63 → 123 → 111 → 243 → 219 → 63 | 6–8 |
| 13814 | 9 → 20 → 27 → 29 → 42 → 55 → 9 | 4–6 |
| 40338 | 1 → 2 → 5 → 6 → 1 | 1–3 |
| 13820 | 63 → 95 → 175 → 375 → 443 → 253 → 126 → 127 → 63 | 6–9 |
| 40554 | 1 → 2 → 5 → 6 → 3 → 1 | 1–3 |

For instance, on 40338 the first zero in R4's profile for 1 can only be at index 1 or 2. For 5 it has to be at 3 or 4. No index can work for both, yet the two numbers lie on the same cycle. This rules out any certificate of the submitted form on 40338. A search failure by itself would never establish this.

The [small witnesses](../examples/d2/examiner/new-rules/cycles.json) can be checked independently using the [Python scanner](../oel/scanner.py) and the [Wolfram test](../wolfram/AlternativeRulesTest.wls). We checked the cycles by direct computation. The deductions about R1 and R4 use the internal lemmas of their general proofs and are given here in ordinary mathematics.

## What the certificates mean

### R1 · A tick that increases the number must spend a point

The first submission reads the binary digits to construct a nonnegative integer $R(x)$. A state can add a constant and multiply the remaining score by a digit-dependent factor. The local comparisons prove

$$
R(F(x))\le R(x),\qquad F(x)>x\ \Longrightarrow\ R(F(x))<R(x).
$$

One can read this as a lexicographic comparison of $(R(x),x)$, with the first coordinate taking precedence. The first coordinate can only drop finitely many times. From its last drop onward, the number itself cannot increase. A finite initial segment has a maximum too. In particular, any cycle with two different values would contain a rise and hence a strict drop that could never be recovered. That limits this rule even with an ideal finder.

### R2 · Follow a smaller starting value

R2 asks for a relation $R$ on pairs of integers with four properties.

1. The orbit of zero is contained in a certified finite set.
2. Each positive $x$ has a partner $y<x$ with $R(x,y)$.
3. If $R(x,y)$ holds, so does $R(F(x),F(y))$ or $R(F(x),y)$. The smaller orbit can pause while the first one advances.
4. For each bound on $y$, all its possible partners $x$ have a common bound.

Induct on the initial $x$. The smaller starting value has a bounded orbit by induction. At every later time the first orbit is related to some point of that smaller orbit, so property 4 supplies its bound. The partner only needs to be smaller at the start. R2 uses finite tables of bit pairs, terminal pairs and obligations on scanner states to prove these properties. The induction compares two orbits, whereas each existing method reasons about one orbit at a time. This difference in proof strategy leaves open whether another encoding can certify the same scanners.

### R3 · Two ordered digit scores above a threshold

R3 permits an arbitrary finite region of exceptions. If an orbit repeats, determinism bounds it. Otherwise it eventually leaves every finite region for good. On that tail R3 checks two scores in lexicographic order. The first may stay unchanged or drop. When it stays unchanged the second cannot increase. The first eventually stabilizes, and the second charges at least one unit per digit, giving a width bound. The scores can use different place values. R3 and R1 share a principle even though they use different tie breakers and R3 permits nontrivial cycles.

### R4 · A score for every unread suffix

Imagine reading from the low bit upwards, charging a nonnegative cost at each digit. Record how much cost remains before reading any digits, after one digit, after two, and so on. The list decreases weakly to zero. The reader rules guarantee that a zero remaining cost after $i$ digits implies $x<2^i$.

The proposed comparison uses **all** these numbers in order. For example, $(2,2,1,0,\ldots)$ can drop to $(2,1,1,1,0,\ldots)$ even though the list of positive entries gets longer. This illustrates the order, without asserting that a particular scanner takes that step. If every tick preserves or lowers the profile, there can be only finitely many strict drops. Once the profile stops changing, one fixed zero position bounds the whole remaining orbit. The general rule permits profiles of unbounded length even though its checking data are finite.

**A restriction visible in the rule itself.** Give zero width zero. If an input has width $n$, its remaining cost is positive before position $n$. At $n$ the unread number is zero and the submitted reader can still charge one point, depending on the parity of its state. Reading one more zero always puts it in an even state with cost zero. The first zero of the profile therefore has index $n$ or $n+1$. Since a strict drop cannot be reversed, a cycle must keep the profile unchanged all the way round. Its largest and smallest widths can differ by at most one. A wider cycle rules out this entire rule, regardless of the finder.

### What is established mathematics?

[Dershowitz and Manna (1979), §2, theorem and following remark](https://www.cs.tau.ac.il/~nachumd/papers/ProvingTerminationWithMultisets.pdf#page=3) prove that finite multisets over a well-founded order inherit well-foundedness. For a total order they compare sorted lists lexicographically. Removing trailing zeros from R4 gives exactly this order on multisets of positive integers. The extra work here is relating a digit calculation to a decrease and a fixed zero position to a width bound.

[Leike and Heizmann, §4.3, Definition 8 and Lemma 6](https://arxiv.org/pdf/1401.5338#page=11) give a lexicographic termination template for affine-linear components, with a strict decrease at each step. [Lean 4.29’s product order](https://github.com/leanprover/lean4/blob/v4.29.0/src/Init/WF.lean#L264-L331) implements the familiar well-founded ordering. Here weak descent is enough for boundedness once a bounded second coordinate controls the integer. The digit scores and finite checks specialize that argument to these scanners.

[Søgaard-Andersen et al., Definition 2 and Theorem 4](https://groups.csail.mit.edu/tds/papers/Andersen/CAV93.pdf#page=4) match a step by a finite execution fragment to establish trace inclusion. [CompCert 3.16, `fsim_simulation`](https://github.com/AbsInt/CompCert/blob/v3.16/common/Smallstep.v#L532-L537) and [`simulation_star`](https://github.com/AbsInt/CompCert/blob/v3.16/common/Smallstep.v#L867-L875) give a formal example with a progress condition for stuttering. R2 only needs a match after each finite prefix, even if the partner pauses forever. Trace inclusion alone gives no numerical bound. The bounded inverse images and induction on smaller starts supply the additional argument. These parallels preclude treating the underlying ideas as inventions of the lab. We make no claim of originality for the precise checks.

## Replay

The [offline evaluator](../oel/examnovel.py) checks the frozen files and re-admits proofs against the bare [examiner](Examiner.md). Every search runs in a separate sandbox with 2 GiB and 30 seconds. Each returned integer list goes to an isolated Lean application with the predeclared 13,000 MiB and 400 seconds per process, using the same limits as the [larger-memory verification](Examiner-finders.md#higher-memory-replay). Only the host theorem, axiom audit and successful kernel replay establish boundedness. The original examiner defaults are unchanged. We ran with `--parallel` on the Mac Studio, one worker per session. Omit the flag for a sequential replay. Resource stops may differ on another host.

From `orbit-evolution-lab` with the [examiner prerequisites](Examiner.md), run

```sh
PYTHONPATH=tests python3 -B -S -m unittest test_examnovel.Protocol
WolframKernel -noinit -noprompt -script wolfram/AlternativeRulesTest.wls
mkdir -p runs
python3 -B -S -m oel.examnovel --run --parallel > runs/alternative-replay.json
```

The notebook checks its local archive before displaying the saved data. **Results** separates the six targets from the controls. **Methods** explains the four ideas. **Machine** lets you inspect an individual outcome and see the target cycles. **Drafts** shows the prompts, submissions and any diagnostics as text. It never evaluates the submitted programs.
