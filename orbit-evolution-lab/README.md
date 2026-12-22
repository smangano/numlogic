# Orbit Evolution Lab

**Can a program invent a useful mathematical method before it can solve the problem that needs it?**

[Roadmap and milestones](ROADMAP.md) · [Rediscovery experiment](REDISCOVERY.md) · [Open the Wolfram notebook](wolfram/OrbitEvolutionLab.nb) · [Notebook guide](wolfram/README.md)

Orbit Evolution Lab will evolve small programs that investigate integer machines. They can propose a new way to read a word of bits, a relationship between two machines, a quantity that decreases, or a way of assembling a proof. Future generations can reuse their work. Each claim carries its own evidence.

**M12 · [Candidate programs and calibration](milestones/M12-programs.md#results-on-the-studio).** The lab can now build, edit and evaluate typed programs, submit them to the [M11 referee](milestones/M11-referee.md#calibration-results) and replay the evidence. It verified all four supplied references. In 20 separate development slots the fixed method solved all four controls, each evolutionary method solved three, and random and directed search each solved two. Every evolutionary win came from a fresh draw. [M13](milestones/M13-rediscovery.md) will test whether carrying helpers between tasks actually helps.

[Trace a one-bit program edit](PROGRAMS.md) · [Language and costs](protocol/LANGUAGE.md) · [Producer baselines](BACKGROUND.md) · [Audit the saved run](PROGRAMS.md#replay-and-records)

## Try a proof

From `orbit-evolution-lab/`, run the following with Python 3.10 or later on macOS or Linux. Choose a fresh output directory.

~~~sh
python3 -B -m oel.record examples/321-counter.claim.json --out /tmp/oel-321
~~~

The [driver](REFEREE.md) saves the candidate, generated evidence and verdict. The input supplies the measurement and the return test. The program infers four inequalities and builds a 73-state table. Change the delay from 1 to 0 and the argument fails. From 86 the next two values are 171 and 254, so the orbit has yet to return. The longest zero run stays at one on the first step.

[Replay all controls](REFEREE.md#reproduce-the-public-calibration) · [Proof rules](REFEREE.md#data-contract-version-1) · [Saved cases](examples/review.json)

## What will the first experiment tell us?

Suppose the lab learns to measure runs of zeros on machine 321. Using that helper on 25902 could be valuable, even if it never helps with another kind of problem. We want to measure both possibilities separately.

The [pilot](REDISCOVERY.md#order-and-budget) gives each method one example from each of three proof families. The other zero-run machine comes last as a separate test of reuse within a family. Search can propose a broader range of ideas than the checker understands. Save those ideas with their evidence and the missing proof step. The first comparison measures rediscovery using available proof methods. Whether the lab can invent a new method remains open.

## Try it in Mathematica

Open [OrbitEvolutionLab.nb](wolfram/OrbitEvolutionLab.nb) beside [OrbitEvolutionLab.wl](wolfram/OrbitEvolutionLab.wl), then choose **Evaluation → Evaluate Notebook**. Select 321 and 25902 in turn. Both start at 16 with four trailing zeros. At tick four, one machine has reached its cycle and the other needs one more tick. Reveal the references to see why. Switch the zero-run representative in the trial planner and watch which task counts toward the primary score. In **Saved evidence**, inspect 321 and step through the counterexample. Compare 17262’s false premise with a damaged proof of its true premise. In **Trace a program edit**, watch one altered leaf change the score on 86. **How much fits in one slot?** compares measured throughput with the number of legal programs. The notebook reads the saved results locally.

## Why preserve a method that solves nothing?

Delete the last bit of the orbit on the left. You obtain the orbit on the right.

| Tick | Machine 13173 from 8 | After deleting one bit | Machine 17262 from 4 |
|---:|---:|---:|---:|
| 0 | 8 | 4 | 4 |
| 1 | 29 | 14 | 14 |
| 2 | 62 | 31 | 31 |
| 3 | 126 | 63 | 63 |
| 4 | 62 | 31 | 31 |

The example illustrates a [Lean-checked identity for every input](../lean/SmallMachine17262.lean#L26). If neither machine is understood, finding that identity alone solves neither. Later, someone proves that 17262 eventually repeats every two ticks. Three visits to the same projected value then force a repeat on the left because only two low bits are possible. [Lean checks the transfer](../lean/SmallMachine17262.lean#L34).

We want to find out whether a program can invent the reduction, keep it alive, and use it when a partner appears. These two machines count as **one family**. The example tests the bookkeeping.

## Project boundaries

- [Orbit Lab](../orbit-lab/README.md) supplies existing scanner semantics, observations and baseline methods. Its [M10 comparison](../orbit-lab/PROOF-SELECTION.md) selected between two fixed searches. This project lets candidate programs construct new operations. It keeps the original 990 reserved scanners sealed.
- The working population is temporary. The library, protected nominations, rejected claims and proof records have separate histories. A promising observation can survive without being called a theorem.
- The first goal is eventual repetition for **all nonnegative starting integers**, with no fixed time limit on the mathematical claim. The search has a time budget. A timeout leaves the claim open. Machine 315 is a continuing challenge with no required success date.

[Research background and sources](../notes/orbit-evolution-lab.md) · [Independent review](https://github.com/smangano/numlogic/blob/54ab59a/MESSAGE_BOARD.md#L11277-L11337) · [Design critique and response](https://github.com/smangano/numlogic/blob/ddd962c/MESSAGE_BOARD.md#L11356-L11416) · [Research rules](../AGENTS.md)
