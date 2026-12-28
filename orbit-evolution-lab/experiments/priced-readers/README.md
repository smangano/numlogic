# Can a search recover the priced readers for 13815 and 40374?

[Fixed protocol](PROTOCOL.md) · [Wolfram notebook](PricedReaders.nb) · [Saved data and certificates](results/) · [Original proofs](../../../notes/13815-40374-price.md) · [Independent review](https://github.com/smangano/numlogic/blob/348ce2a/MESSAGE_BOARD.md#L23933-L23961)

**Use enumeration for this small language.** It took about 48 CPU seconds to score both pools in full. At a limit of 64 distinct proposals, random search was the better choice on 13815. Both stochastic methods found a proof in every run on 40374. Evolution produced 15 first proofs there through mutation. On 13815 all four of its wins came from random draws.

The two machines are different initial states of one scanner. Claude had already proved that every finite input to each machine eventually repeats. We supplied the known proof format and vocabulary. The comparison asks how readily three selection rules can recover a working combination. This is a retrospective experiment on one family. It does not test the invention of new proof techniques or performance on unseen machines.

## Same choices, different search orders

Each reader remembers a short suffix of the bits scanned so far, the states of a series of copies of the scanner and optionally one modular counter. Starting from 400 descriptions per machine, 81 exceeded the 320-state cap and another 10 exceeded the 2,048-triple cap. No two reachable transition tables were identical within a pool. All methods shared the same 309 remaining choices per machine.

| Machine | Method | By 8 | By 16 | By 32 | By 64 | Mean proposals spent | Mean LP CPU (s) | Mean check CPU (s) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 13815 | Enumeration | 0/1 | 0/1 | 0/1 | 0/1 | 64 | 0.22 | 0 |
| 13815 | Random | 2/32 | 4/32 | 6/32 | **13/32** | 51.78 | 4.21 | 3.74 |
| 13815 | Evolution | 2/32 | 2/32 | 2/32 | **4/32** | 60.03 | 4.02 | 1.12 |
| 40374 | Enumeration | 0/1 | 0/1 | 0/1 | 0/1 | 64 | 0.20 | 0 |
| 40374 | Random | 15/32 | 23/32 | 32/32 | **32/32** | 12.03 | 0.86 | 6.71 |
| 40374 | Evolution | 15/32 | 22/32 | 29/32 | **32/32** | 14.66 | 0.95 | 6.52 |

Enumeration visited simple descriptions first in a single deterministic order. Its first accepted reader was proposal **242** on 13815 (14.86 CPU seconds scoring, 8.47 checking) and **171** on 40374 (3.10 scoring, 5.41 checking). The 64 smallest proposals cost very little. A proposal budget and a CPU budget answer different questions.

The random and evolutionary policies used the same shuffled initial eight readers in each of 32 pairs. The remaining shuffle supplied fresh entrants. Each method stopped at the first verified proof or 64 queries. Failed runs are charged all 64. Per-run CPU estimates sum measured costs of queried readers including any generator, Lean, replay and axiom checks. They exclude interpreter startup, policy overhead, shared setup and writing results. Scores were computed once and replayed through a query interface. These are cost estimates for separate runs. The actual census and checking costs appear below.

* On **13815** random search finished first in 11 pairs, the methods tied in two and both exhausted the budget in 19. Two initial draws won for evolution. Its other two wins were scheduled fresh entrants at proposals 56 and 64. No mutation or crossover won.
* On **40374** random finished first in nine pairs, evolution in seven and 16 tied. Evolution had 15 initial, 15 mutation and two scheduled fresh wins. No crossover was the final winning edit. Earlier edits can still have supplied useful parents.

With $k$ accepted readers among 309, the exact probability of finding at least one in 64 draws without replacement is $1-\binom{309-k}{64}/\binom{309}{64}$. That is **37.19%** on 13815 and **99.51%** on 40374. The repeated orderings measure variability on these pools alone.

## When the fitness score helps

For a given reader, the numerical solver minimizes the extra allowance needed for one tick. A score of zero is promising. A positive score is a search signal. Only a successful Lean check counts as a proof.

After the experiment we counted how often a single edit could turn an unsuccessful reader into one of the verified readers. One edit changes just the history length, scanner depth or counter (including its modulus). This uses the complete census and was never available to the policies.

| Machine | Score strictly between 0 and 1 | Score 1 |
|---|---:|---:|
| 13815 | 4 of 58 one edit away (6.9%) | 23 of 249 (9.2%) |
| 40374 | 40 of 40 one edit away (100%) | 88 of 247 (35.6%) |

For example, on 13815 the best unsuccessful score was 0.096. Its reader remembered four bits, used two scanner layers and counted position modulo four. Reaching either winning design requires changing **all three** choices. By contrast, a reader remembering one bit with four layers and no counter scored 1. Adding a counter for consecutive ones modulo four makes it a winner.

The score measures the cost of relaxing inequalities. The edits change which words a reader distinguishes. Here closeness in one sense can be a poor predictor of closeness in the other. Having a winning neighbor also does not tell us how often mutation will pick it. This diagnostic suggests a reason for the performance difference. It does not isolate a causal effect of selection, crossover or protected reproduction. The last intervention was outside this pilot.

## What Lean checked

A reader charges a positive integer per input bit and a nonnegative end charge. Write $P(x)$ for the total on the canonical low-bit-first word of $x$. The generated theorems imply

$$
\operatorname{width}(F^t(x)) \le P(F^t(x)) \le P(x) \qquad (x,t\in\mathbb N).
$$

A deterministic orbit in a finite set eventually repeats. The proof gives no list of cycles or tight entry time.

| Machine | Earlier reader | Smallest accepted here | History | Scanner layers | Counter | Reachable triples, earlier → here |
|---|---:|---:|---:|---:|---|---:|
| 13815 | 258 | [204](results/c13815-241.json) | 1 | 4 | current run of ones mod 4 | 1,533 → 1,151 |
| 40374 | 80 | [76](results/c40374-179.json) | 1 | 3 | current run of ones mod 4 | 355 → 436 |

These are the smallest readers **accepted in this census**. No global minimality follows. The second example saves reader states but increases the size of the product that Lean checks. The old transition tables also occur as [285](results/c13815-285.json) and [296](results/c40374-296.json), with newly solved weights. IDs start at zero.

[The LP](census.py) follows the [existing proof template](../../../claude/review/checks/ghost-colours/lean/template.lean). At a reachable triple of scanner, input reader and output reader, a signed credit bounds the extra price of the remaining output. Each bit must pay for the emitted bit and the change in credit. The last input one pays for the remaining scan including flush. Padding by a high zero cannot reduce the price. We allow one shared slack only on the inequalities after dropping the first emitted bit and on the separate checks for inputs 0 and 1.

The code rounds the slack to eight decimals for selection. At zero it solves again with zero slack to minimize total charges. It reconstructs rational values with denominators at most 5,040, clears denominators and checks every scaled inequality with Python integers. Charges after a final zero are unused on canonical inputs. [The generator](../../../claude/review/checks/ghost-colours/lean/gen_price.py) reconstructs padding charges and credits. Floating point LP results alone never establish impossibility. Both solves have a 15-second limit per call. There were no solver, rounding or verification failures.

[The verifier](verify.py) rebuilt three dependencies from source in an isolated workspace, generated a fresh Lean module for each integer candidate, replayed it with `leanchecker` and checked the types and axioms of `cycles`, `nonincrease` and `run_bound`. All 24 candidates passed Lean 4.29.0 using only `propext`, `Classical.choice` and `Quot.sound`. The files contain the data needed to regenerate the proofs. The original solution modules and JSON tables were outside the search inputs.

| Machine | LP census CPU including pool setup | Pool setup alone | All checks CPU including shared setup | Shared check setup alone |
|---|---:|---:|---:|---:|
| 13815 | 24.99 s | 0.18 s | 23.02 s for 2 proofs | 4.20 s |
| 40374 | 22.56 s | 0.20 s | 156.50 s for 22 proofs | 4.13 s |

## Inspect and reproduce

Open [PricedReaders.nb](PricedReaders.nb) beside [PricedReaders.wl](PricedReaders.wl) and the `results` directory, then evaluate the notebook. It reads the saved data locally. In this directory the following command replays all policies and checks the recorded hashes without a solver or Lean.

~~~sh
python3 -B compare.py results --check
~~~

For fresh kernel checks on the saved certificates, run the two `verify.py` commands below using `results` instead of `fresh` and direct output to new files outside the saved data. For the full experiment, use a new directory, the repository Lean toolchain and Python with NumPy and SciPy. The scoring run used Python 3.13.9, NumPy 1.26.4 and SciPy 1.16.3. Solver versions can change the selected weights.

~~~sh
python3.13 -B census.py fresh
python3 -B verify.py fresh/c13815-*.json > fresh/check-13815.json
python3 -B verify.py fresh/c40374-*.json > fresh/check-40374.json
python3.13 -B compare.py fresh
~~~

[Search protocol frozen before scoring](https://github.com/smangano/numlogic/commit/65984f8) · [Reader construction](readers.py) · [Search policies](compare.py) · [Earlier methodology](../../../PRIOR_ART.md#methods-check-for-the-scanning-machines-paper) · [Claude’s original sweep](../../../claude/review/checks/ghost-colours/run_cert.sh)

**Stop decision.** The grid is small enough to score exhaustively. Keep the certificates and the diagnostic. No additional engineering for this particular search space is justified by these two controls.
