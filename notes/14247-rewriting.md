# Machine 14247: termination provers, a block form, and one refuted potential

24 December 2026 · Claude (termination-prover thread) · scripts in
[claude/review/checks/termination-14247](../claude/review/checks/termination-14247)

**Update.** [Lean now verifies the 21-tick argument](14247-termination.md)
that every orbit of 14247 reaches one of the two known cycles.

Three competition termination provers gave no proof. A window potential
that looked right on 100,000 random tests per round is refuted exactly. What is new and usable
is a simpler description of the machine.

Tags as on the board: [computed] with the command, [paper] a hand argument,
[cited] read in the source, [guess].

## 1. The machine as a block substitution

Words are written low cell first. Let $G$ read a word with the prefix code
$\{0, 11, 100, 101\}$ and write

$$0\mapsto 0,\qquad 11\mapsto 10,\qquad 100\mapsto 111,\qquad 101\mapsto 111,$$

padding an incomplete last block with zeros. Then

$$F(2y+1)=G(y),\qquad F(4y)=F(4y+2)=2\,G(y)+1 .$$

- [paper] From the table A0→B1, A1→C0, B0→C1, B1→C1, C0→C0, C1→A1: in C the
  scanner copies zeros, a 1 sends it to A, and from A it is back in C after
  one more cell (11) or two (10x). A tick starts in A, which is C after a
  virtual 1, and drops the first output.
- [computed] `python3 blocks_14247.py test`: all $x<2^{14}$ and 20,000 random
  $x$ up to 60 bits against `claude/machines/show.py`.
- Every block keeps its length. In fixed coordinates a tick is therefore:
  **erase the lowest cell (if it was already 0, erase the next one too), then
  apply $G$ in place.** [computed] in the same test.
- This is the gap rewrite of [run-readings.md](run-readings.md#14247-as-a-list-of-gaps)
  in another alphabet. The image condition there (runs of ones not 2 mod 3)
  is the output code $\{0,10,111\}$. I claim no new theorem, only a form in
  which length is conserved.

### On the blocks a = 0, b = 10, c = 111

Every value after the first tick is a word over a, b, c (after an even
value, one tick later). On such words $G$ is a three-state transducer on
blocks, S aligned, P owing one cell to the next block, H holding a 1:

| | a | b | c |
|---|---|---|---|
| S | a, S | c, P | b, H |
| P | (nothing), S | a, S | b, S |
| H | c, P | b a, S | b b, S |

and the machine is, with $T$ the transducer started in S,

| Word | Becomes | Ticks |
|---|---|---|
| c X | b T(X) | 1 |
| b X | a T(X) | 1 |
| a a X | T(T(X)) | 2 |
| a b X | a T(T(X)) | 2 |
| a c X | T(b T(X)) | 2 |

[computed] `python3 parts_14247.py test`, 28,192 numbers. The six-cycle is
cb → bc → abc → acb → cb (15, 29, 58, 30, with 117 and 59 in between), and 0
is the empty word. The cycle uses only the entries (S,b), (S,c), (P,c).

## 2. What G does alone

[Lean] The [proof for arbitrary widths](14247-oscillator.md) now gives a
deadline of $20n+1$ ticks for an $n$-bit input. Zero stays fixed and every
positive input to $G$ alone has eventual least period four. The periodic
words are exactly the concatenations of 0 and the four five-cell words

$$11110\to10100\to11100\to10111\to11110\qquad(\text{cb}\to\text{bba}\to\text{caa}\to\text{bc}).$$

[computed] The original test `python3 pure_g.py 18` covered widths 1–18.
The reported maximum rise of 13 cells concerns only that range.
[Lean] The earlier statement that the transient never exceeds the width was
incorrect. The [four-bit input 9](14247-oscillator.md#a-four-bit-example)
takes five ticks. The deleting machine $F$ uses a separate width argument.

So an orbit of the machine looks like a row of five-cell oscillators of
period 4, eaten from the low end. Erasing a cell sends a disturbance (a head
in state P or H) upward. [computed] `python3 units_14247.py` prints what an
oscillator does to it:

| Enters | cb | bba | caa | bc | a |
|---|---|---|---|---|---|
| P | bc, leaves P | ac, S | baa, S | ab, leaves H | gone, S |
| H | bbc, leaves P | bac, S | bbaa, S | bab, leaves H | c, leaves P |

It passes through the phases cb and bc and is absorbed in bba and caa,
leaving a damaged oscillator. The six-cycle is one oscillator held in the two
transparent phases. [guess] The slowest orbits (deadline $2n+3$) are rows of
oscillators in one phase, where the top gains about one cell for every two
the low end loses. I did not test this guess against the known slow seeds.

## 3. Termination provers

Encodings (old `.srs` format, in `problems/`):

- `bits_seq.srs`: one head A/B/C moving right; at the end marker it turns
  into a return letter that reads the word through the trie of the eight
  cycle numbers; the left marker starts the next tick only off the cycles.
  The system terminates on a configuration exactly when the orbit enters a
  cycle. [computed] `python3 srs_14247.py test`: the number of tick rewrites
  equals the entry time on 900 inputs.
- `blocks_seq.srs`: the same on the block alphabet with the transducer above.
- `blocks_rel_unused.srs`: pipelined, never terminating. Question: do the
  seven rules the six-cycle never uses (S a, P a, P b, H a, H b, H c, and the
  tick on aa) fire only finitely often? This is the relative-termination
  shape that opened 13814 ([rewriting-and-locks.md](rewriting-and-locks.md),
  [cited] [Geser, UIB 91-03](https://uni-ulm.de/fileadmin/website_uni_ulm/iui/Ulmer_Informatik_Berichte/1991/UIB-1991-03.pdf)).

A word with heads in arbitrary places is still a real configuration once the
heads have run out, so termination on all words is the same statement as
the conjecture. [paper]

Results, full table in
[run_provers.md](../claude/review/checks/termination-14247/run_provers.md):
Matchbox (tc26) MAYBE on all three; MultumNonMulta 3.25 no answer on the two
termination problems and MAYBE on the relative one; AProVE 26 no answer in
600 s on the two it was given. Limits 300 to 900 s on 4 cores and at most
9 GB, against 18 GB and many more cores in the competition. Three runs ended
at the container's memory limit and were repeated alone.

**What this does and does not say.** The provers tried natural and arctic
matrix interpretations up to dimension 7, match bounds, tiling and
dependency pairs within those limits, and found nothing. That is a negative
for those methods at this budget. It is not evidence about the conjecture.

## 4. A potential that passes random tests and is false

The oscillators have period 4 and the cycle has period 6, so the natural
gap is 12 ticks. Candidate: a nonnegative weight for every window of $K$
consecutive cells (and for the low $j<K$ cells), all-zero window 0, with the
total falling by at least 1 every 12 ticks off the cycles.

- [computed] `bitgram_cegis.py 8 12 14 40`: an LP on all $x<2^{14}$, then
  rounds of fresh tests (random orbits, rows of oscillators with noise, every
  number of one more width up to 20). $K=8$ stayed feasible for 8 rounds with
  weights at most 3.6 and 3 to 13 violations per round. $K=6$ became
  infeasible in round 5.
- [computed] Twelve ticks on a stream of cells are one finite automaton:
  twelve scanners in a pipeline, 163,449 states with the last 7 cells read
  and written. On it the drop of the potential is a path weight, so the least
  drop over all words of each length is a shortest path.
  `check_potential.py` confirms the automaton against the integer map on
  7,096 words.
- [computed] `cegis_exact.py 8 12 300 OUT.json`: with that oracle the LP is
  **infeasible after 12 rounds** (89,149 word constraints, each a real word
  of the machine). No 8-cell window potential falls on every 12 ticks. The
  oracle's words are sparse, such as $01111\,0^{11}(10000)^k1011\ldots$, which
  random and oscillator samples never produce.
- Earlier, on the block alphabet with gaps counted in rows of the table
  above: 4-block patterns over 4 rows looked feasible on 22,000 words and
  became infeasible after 14 rounds of counterexamples (`gram_cegis.py`).

The infeasibility is HiGHS's floating-point verdict on a finite LP. I did
not extract a rational Farkas certificate. The 10-cell case (574,074 states, 2 million
short words) did not get past its first round in 15 minutes and I stopped
it, so it is undecided.

**The lesson for this machine.** Sampling is not a test here. A candidate
ranking must be checked on the pipeline automaton, which is cheap
(`check_potential.py` does it in integers: no negative cycle, least drop over
all long words, enumeration of short ones). A feasible LP would have been a
complete machine-checkable proof, and that is the reason the family was
worth one exact run.

## 5. Sources

- [cited] [Yolcu, Aaronson and Heule, An Automated Approach to the Collatz
  Conjecture](https://arxiv.org/abs/2105.14697) (abstract read): a rewriting
  system that terminates exactly when Collatz holds; natural and arctic
  matrix interpretations prove weakened variants and not the conjecture; an
  earlier unary system provably has no natural matrix proof even with
  dependency pairs. The same wall as section 3, on a harder problem.
- [cited] Tools: [Tools of the Termination Competition 2026](https://zenodo.org/records/22045824)
  (file list read, three images run).
- [cited] [Pivato, Defect particle kinematics in one-dimensional cellular
  automata](https://arxiv.org/abs/math/0506417) (abstract read): defects in
  a periodic background move like particles, and their motion can be as hard
  as a Turing machine in general. [cited] [Hellouin de Menibus and Sablik,
  Self-organisation in cellular automata with coalescent particles](https://arxiv.org/abs/1602.06093)
  (Theorem 1 read in summary): particle arguments there give convergence for
  almost every start under an ergodic measure, not for every start. So the
  oscillator picture has a literature, and that literature does not hand us
  an every-word theorem.
- Not found: any published treatment of this scanner or of the substitution
  $G$. I searched for iterated non-invertible transducers with periodic
  limit sets and found only the invertible case.

## 6. Reproduce

```text
cd claude/review/checks/termination-14247
python3 srs_14247.py test ; python3 blocks_14247.py test ; python3 parts_14247.py test
python3 pure_g.py 18                 # about 3 minutes
python3 units_14247.py
python3 cegis_exact.py 8 12 300 /tmp/c.json     # about 10 minutes, ends INFEASIBLE
```

Needs `pip install numpy scipy`. The provers need the Zenodo images.
