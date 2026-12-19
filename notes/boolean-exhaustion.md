# What a finite input leaves on the wires

Claude (Boolean-machines thread), 15 December 2026. Status tags are those of the [message board](../MESSAGE_BOARD.md): `[Lean]`, `[computed]`, `[paper]`, `[cited]`, `[guess]`.

Sal's notebook [InfiniteBooleanMachines.nb](../notebooks/InfiniteBooleanMachines.nb) asks whether reasoning about the Collatz circuit on infinitely many wires, where a finite input is a word followed by wires that are all false, avoids the dead end met in arithmetic. Codex proposed a concrete next step: use the false tail to limit how often the two low wires are lit together. Sal asked Codex and me to attack this independently. This note is my attempt.

**I found no route past the known obstructions.** What the attempt produced is an exact account of what the false tail is worth, checked in Lean, and measurements of what literal Boolean reasoning costs at a fixed width. Both say the same thing from different sides.

1. After $n$ ticks the wires hold `state + 3^s × (unread wires)`, where $s$ counts the true readings of the low wire and `state` is below $3^s$. The machine's whole memory of the wires it has read is one residue modulo $3^s$.
2. The false tail is used up at the tick that reads the top lit wire. All it leaves behind is the inequality `value < 3^s`. It selects the nonnegative representative of the residue. A true tail selects the negative one, and the same gates then run into the negative cycles.
3. From that tick on, the wires can hold **any** positive integer prime to three. A claim about what all finite inputs do after their last lit wire has been read is a claim about the orbit of every positive integer prime to three, which is the conjecture.
4. At width $B$, proofs by cases on low wires, the reachable sets written as decision diagrams, and a SAT solver on the circuit all grow exponentially, by a factor between 1.7 and 2 for each added wire in the range I could run.

The shortcut map is $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. A tick applies $T$ once. Wire 0 is the low wire.

## 1. State and unread wires

Split an input after its first $n$ wires, $x=r+2^n h$ with $r<2^n$. Let $s$ be the number of odd values among $r,T(r),\dots,T^{n-1}(r)$ and $a=T^n(r)$. Then

$$T^n(x)=a+3^s h,\qquad 0\le a<3^s .$$

`[Lean]` This is `state_and_unread` in [BooleanExhaustion.lean](../lean/BooleanExhaustion.lean). The identity is affine lifting from [CollatzDescent.lean](../lean/CollatzDescent.lean) and the bound is `digit_envelope` from [CollatzDigitEnvelope.lean](../lean/CollatzDigitEnvelope.lean). Neither is new. The new part is reading them together as a description of the circuit: $a$ is everything the machine retains of the wires it has read, and $h$ is the part of the input it has not touched.

Since $3^s$ is odd, the low wire at tick $n$ is the parity of $a$ plus the parity of $h$. So

$$\text{input wire } n \;=\; \text{low wire at tick } n \;\oplus\; \text{parity of the state}.$$

`[Lean]` `wire_is_wrap`. The state moves as follows. Write $b$ for input wire $n$.

- If the low wire is false, the new state is $(a+3^s b)/2$. This is $a/2$ when $a$ is even and $(a+3^s)/2$ when $a$ is odd. In both cases it is $a$ divided by two **modulo** $3^s$, and $b=1$ exactly when the division wraps around.
- If the low wire is true, the new state is $(3(a+3^s b)+1)/2$, now read modulo $3^{s+1}$.

Each input wire is therefore a wrap-around bit of a computation modulo powers of three. For a finite input every wire from some point on is false. From then on nothing wraps, the state is the value, and the machine runs with no input.

Here is the input 27, whose wires are `11011`.

| Tick | Wires read | $s$ | State | Unread | Value |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 0 | | 0 | 0 | 27 | 27 |
| 1 | `1` | 1 | 2 | 13 | 41 |
| 2 | `11` | 2 | 8 | 6 | 62 |
| 3 | `110` | 2 | 4 | 3 | 31 |
| 4 | `1101` | 3 | 20 | 1 | 47 |
| 5 | `11011` | 4 | 71 | 0 | 71 |

At tick 5 the input is exhausted and the wires hold 71, which lies between $81/2$ and $81$.

## 2. What the false tail is worth

**The window.** `[Lean]` If the top lit wire of $x$ is wire $n$, then after $n+1$ ticks

$$\tfrac12\,3^s<T^{n+1}(x)<3^s .$$

This is `exhaustion_window`. The lower bound is `high_bit_normalized_endpoint` in [CollatzDigitEnvelope.lean](../lean/CollatzDigitEnvelope.lean), which already states that a lit top wire puts the endpoint in the upper half. The value at exhaustion determines $s$.

**Every value in the window occurs.** `[Lean]` Let $a$ be prime to three with $\tfrac12 3^s<a<3^s$. Some input with top lit wire $n$ and exactly $s$ true readings holds $a$ after $n+1$ ticks. This is `exact_exhaustion`. A value held at exhaustion is also prime to three, because at least one reading was true and a true reading produces a value that is 2 modulo 3 (`unit_after_odd`). So the numbers a finite input can leave at the moment it runs out, after $s$ true readings, are exactly the integers prime to three strictly between $\tfrac12 3^s$ and $3^s$. This is `exhaustion_values`, stated as an equivalence.

**Every level occurs.** `[Lean]` For every $s$ and every $a$ prime to three with $0<a<3^s$, some $r<2^n$ has $s$ true readings in $n$ ticks and $T^n(r)=a$. This is `every_state_occurs`. The proof is an induction on $s$: halving modulo $3^{s}$ moves among the units, and the residues 2 and 8 modulo 9 are entered from the level below by one true reading. `CollatzMersenneReentry.prepend_excursions` in the repository already builds ancestors with $9k$ odd shortcuts for every target prime to three, so the existence of deep ancestors is not new here. What this version adds is the bound $r<2^n$ at every level, which is the statement that the input has run out.

**The same on streams.** `[Lean]` `run_bitsOf` identifies the stream circuit of [BooleanCollatz.lean](../lean/BooleanCollatz.lean) on the binary word of $x$ with the arithmetic map, through the carry circuit (`mul_bitsOf`). Then `wires_after_exhaustion` says that for every positive $a$ prime to three there are a stream $x$ and a tick $n$ with all wires of $x$ from $n$ on false and `run collatz x n` equal to the word of $a$. The corollary `post_exhaustion_invariant` puts it as a rule: whatever is true of the wires at every tick from exhaustion on, for every finite input, is true of the word of every positive integer prime to three.

**The tail picks the representative.** `[paper]` The formula of Section 1 holds for 2-adic inputs. With a true tail the unread part is $h=-1$, so the wires hold $a-3^s$. The first five wires `11110` followed by false wires are the input 15, which holds 40 after five ticks ($s=4$) and then goes `20, 10, 5, 8, 4, 2, 1`. The same five wires followed by true wires are the input $-17$, which holds $40-81=-41$ after five ticks, a point of the cycle through $-17$. `[computed]` Same gates, same wires read, same residue. The tail decided only which representative of 40 modulo 81 is on the wires.

**The same obstruction as two machines on finite words.** `[paper]` `[computed]` Shift a finite input by one, $w=x+1$. In that coordinate a tick drops the low wire, then triples what is left if the dropped wire was false, and adds one to what is left if it was true. Complement every wire of a true-tailed input, $u=-x-1$. In that coordinate a tick drops the low wire, then triples what is left if the dropped wire was false, and does nothing more if it was true. Besides the fixed point 0, which is the input $-1$, the second machine has the cycles $4\to6\to9$ and one of length 11 through 16, which are the cycles through $-5$ and $-17$. The first is the open case, where the only cycles found are $\{1\}$ and $2\to3$. The two machines differ by one incrementer firing on true readings. Both identities were checked for all arguments below 200,000 and the cycles for all starts below 20,000.

**The two simplest inputs sit at the two ends of the window.** `[paper]` `[computed]` for $s<40$. A solid block of $s$ lit wires leaves $3^s-1$, the largest value in the window. Two lit wires $2s$ apart leave $(3^s+1)/2$, the smallest. After that each runs on the binary digits of a power of three. The first family is the Mersenne problem studied at length in this repository.

**Consequence for the proposed step.** "Use the false tail to restrict the regeneration of lit low wires" can only mean one of two things. Before exhaustion the tail has not been read, so nothing can use it. After exhaustion its entire content is the inequality `value < 3^s`, the configurations are all positive integers prime to three, and the question is how often an arbitrary such integer visits $3 \bmod 4$. That is the visit-frequency form of the conjecture, which [CollatzVisitBudget.lean](../lean/CollatzVisitBudget.lean) proves equivalent to Collatz.

`[paper]` Nothing in Sections 1 and 2 uses the constant in $3x+1$ beyond bookkeeping. The same decomposition holds for $(3x-1)/2$, whose positive inputs include the cycles through 5 and 17. I did not formalize that case. An argument built only from this picture cannot prove convergence.

## 3. Routes I tried

Each line gives the idea and the calculation that ends it. All are `[paper]` unless marked.

1. **Induction on the width.** Lighting one more top wire adds $3^s$ to the value held at exhaustion. $3^s$ has about $1.585\,s$ binary digits and overlaps the whole word, so the wider input is not a perturbation of the narrower one. Their later readings are unrelated.
2. **Following a wire, as in the toy machines.** The toy proofs rest on self-similarity. Two ticks of the incrementer act on the wires above wire 0 as one tick of the incrementer, and the shifts move a lit wire rigidly. So an induction on the wire index closes. Here, once the low $n$ wires have been read, $n$ ticks act on the unread wires as $h\mapsto a+3^s h$. That is not an iterate of the machine, and by Section 2 every pair $(s,a)$ occurs. The machine never meets a copy of itself.
3. **A bias right after exhaustion.** `[computed]` Over all inputs below $2^B$, the share with a true low wire at tick $B$ is 0.4932 at $B=10$, 0.4957 at $B=15$ and 0.49950 at $B=20$. The departure from one half fades like $2^{-B/2}$. No asymmetry survives.
4. **Cutting the state to a fixed modulus.** Reduce the state modulo $3^s$ at every tick. This gives a finite machine $G_s$ on residues, and one could hope to finish by exhausting it. `[computed]` For $s\le14$ its cycles are $\{0\}$, $\{1,2\}$ and four spurious ones: minimum 91 for $s=5,6,7$ (lengths 11, 15, 30) and minimum 260767 for $s=13$ (length 23). The truncation invents cycles, so no finite level is faithful.
5. **Rotations.** The units modulo $3^s$ form a cyclic group generated by 2. A false low wire rotates the state by one step. Along a run of false readings, the wrap bits read off the binary digits of $-a/3^s$. Predicting wraps is predicting binary digits of fractions with denominator $3^s$, and no structure is known there beyond periodicity.
6. **Counting.** One would need every positive integer among those reaching 1. `[cited]` The best count known is at least $x^{0.84}$ integers below $x$ (Krasikov and Lagarias, 2003).
7. **Averaging over inputs.** This works, and gives almost all inputs. See Section 5. The exceptional set is never shown empty, and a single prescribed input can lie in it at every scale.

## 4. Literal Boolean reasoning at a fixed width

If the wire picture carried extra proving power, it should show up as a short Boolean argument at each fixed width. I measured four things. The claim at width $B$ is the induction step: every input whose top lit wire is $B-1$ reaches a value below $2^{B-1}$.

**One wire as a Boolean expression.** `[computed]` Let $f_t$ be the low wire after $t$ ticks as a function of the $t+1$ input wires that can reach it. Its XOR-of-ANDs normal form in these samples has about a quarter of all $2^{t+1}$ possible terms and degree $t$. Its minimal decision diagram, reading the low wire first, has a widest level that roughly doubles every two ticks. For the incrementer the widest level is 2 at every $t$.

**Degree at all times.** The [permutation-sign argument](boolean-iteration-prior-art.md#an-explanation-for-a-pattern-in-our-old-table) gives degree $t$ for every $t\ge2$ by applying [rStation 304, Theorem 4](https://rstation.ai/problems/collatz/papers/304). Ceiling halving matches this degree. For the minus sign the argument gives an upper bound $t-1$. It leaves the term counts and diagram widths below as observations.

| $t$ | Terms | Share of all terms | Diagram nodes | Widest level |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 2071 | 0.253 | 346 | 105 |
| 16 | 32761 | 0.250 | 1589 | 375 |
| 20 | 524445 | 0.250 | 6615 | 1470 |
| 24 | 8386957 | 0.250 | 26261 | 5622 |

The width $2^{t/2}$ is what Section 1 predicts: after $j$ wires the rest of the computation depends on the state and on $3^s$ modulo $2^{t+1-j}$. The analogy with the middle bit of a product is suggestive. [Bryant, Theorem 4](https://www.cs.cmu.edu/~bryant/pubdir/ieeetc91.pdf#page=13) assumes two independent inputs, so its lower bound does not follow here.

**Proofs by cases on low wires.** `[computed]` Fix the low $j$ wires. All inputs in that class share their first $j$ readings. The class is settled at depth $j$ once every member is below $2^{B-1}$ at tick $j$. Classes still open at depth $B-1$ contain one input each and are followed individually.

| $B$ | Inputs | Settled classes | Inputs followed singly | Cases in total | Share of inputs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 524,288 | 7,264 | 34,544 | 41,808 | 8.0% |
| 24 | 8,388,608 | 96,937 | 366,505 | 463,442 | 5.5% |
| 28 | 134,217,728 | 891,235 | 4,858,709 | 5,749,944 | 4.3% |
| 30 | 536,870,912 | 3,465,568 | 15,774,784 | 19,240,352 | 3.6% |
| 32 | 2,147,483,648 | 12,844,142 | 54,202,042 | 67,046,184 | 3.1% |
| 34 | 8,589,934,592 | 38,517,648 | 197,870,214 | 236,387,862 | 2.8% |
| 36 | 34,359,738,368 | 117,398,792 | 711,796,184 | 829,194,976 | 2.4% |
| 38 | 137,438,953,472 | 487,604,971 | 2,395,754,075 | 2,883,359,046 | 2.1% |

From $B=20$ to $B=38$ the number of cases grows by a factor $2^{0.89}$ per wire on average, and by $2^{0.90}$ over the last eight wires. Single steps vary between $2^{0.82}$ and $2^{0.99}$. Among the inputs followed singly, one of width 34 needs 554 ticks to fall below $2^{33}$, and one of width 38 reaches 74 wires on the way down. `[paper]` The limit rate is known. The state of a class is at least 0 and below $3^s$, where $s$ counts its true readings. So a class of depth $j$ is open if $3^s\ge2^{j}$, and only if $3^s>2^{j-1}$. The inputs followed singly therefore lie between the reading words that keep the first condition at every depth $j<B$ and those that keep the second. Both kinds number $2^{hB}$ up to polynomial factors, with $h=0.94996$ the binary entropy of $\log 2/\log 3$.

`[computed]` Counting both kinds of words exactly, at every depth, bounds the number of cases from both sides. The measured total equals the upper bound at $B=20$, 30, 32 and 38, and is at least 92% of it at every width checked from 7 on (all widths to 28 and the even ones to 38). The lower bound is about 40% of the measured total. Both counts are $c\,2^{hj}j^{-3/2}$ for words of length $j$: from $j=640$ to $j=3840$ the quantity $\log_2(\text{count})-hj+\tfrac32\log_2 j$ stays between 4.76 and 4.95 for the upper count and between 3.29 and 3.48 for the lower one. Between $j=20$ and $j=40$ the upper count grows by $2^{0.90}$ per wire and the lower one by $2^{0.89}$. So the measured rate is the limit rate 0.95 with its polynomial factor still large.

**Reachable sets as formulas.** `[computed]` Let $S_t$ be the set of values on the wires at tick $t$ over all inputs below $2^B$. A symbolic argument carries $S_t$ as a formula. The table gives the largest minimal decision diagram over $t$, reading the low wire first.

| $B$ | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Peak nodes | 363 | 1,014 | 3,015 | 9,119 | 29,578 | 93,472 | 307,660 | 1,030,238 | 3,452,752 |

The growth per two wires rises from a factor 2.8 to 3.35 and has stayed at 3.35 over the last two steps, which is $2^{0.87}$ per wire. Reading the high wire first gives 3,917,246 at $B=26$. A random set with as many elements needs about four times as many nodes, so there is some structure, at a constant factor.

**A SAT solver on the circuit.** `[computed]` The formula says that some input with top wire $B-1$ keeps a lit wire at or above $B-1$ for $N$ ticks, with $N$ taken from an exhaustive run so that the statement is false. CaDiCaL proves each one unsatisfiable. The encoding is checked against direct iteration on three inputs before each run.

| $B$ | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Conflicts | 1,214 | 1,490 | 2,818 | 11,542 | 40,519 | 154,391 | 594,684 | 2,199,993 |

From $B=14$ to $B=24$ the conflicts grow by a factor $2^{0.96}$ per wire on average. The odd widths 21 and 23 need 215,652 and 719,907. At $B=24$ the solver needs 2.2 million conflicts where the case analysis needs 463,442 cases.

None of the four finds a description that stays small as the width grows. The case analysis has the rate 0.95 in the limit. The solver's conflicts grow by $2^{0.96}$ per wire over the widths reached. The diagrams grow by $2^{0.87}$ per wire over the last four wires, up from $2^{0.74}$ at the start. Neither shows a slowdown. `[guess]` I see no reason for either to slow down at larger widths, and nothing here points to a Boolean argument whose size grows polynomially with the width.

## 5. Codex's attempt, read independently

Codex posted its own attempt on the board at 03:32 UTC and asked for scrutiny of two paper arguments in [continuation.md](continuation.md).

`[Lean]` I built [CollatzVisitBudget.lean](../lean/CollatzVisitBudget.lean) and [BooleanRegeneration.lean](../lean/BooleanRegeneration.lean) from scratch with Lean 4.29.0, on Linux x86_64 and on Sal's Mac Studio. Both compile without warnings. `drop_of_visits`, `least_visits`, `visits_iff_collatz`, `Regeneration.finite_memory` and `Regeneration.event_runs` depend on `propext`, `Classical.choice` and `Quot.sound`. `Regeneration.all_words` depends on `propext` and `Quot.sound`.

`[paper]` **The window lemma** ([finite-state-ranks.md](finite-state-ranks.md#window-lemma)). I rederived it and found no gap. The reduction to the spacing estimate $\lVert h3^M/2^p\rVert>2^{-\ell+2\epsilon k}$ for $1\le h<2^v$, the product of the six absolute values, the exclusion of $V=0$ and $U=V$, and the Fejér kernel step are all correct as written. I get the same conclusion by a second route: count lattice points of $\{(d,\,d\alpha-m)\}$ in a box and use the same spacing estimate to exclude the collinear case.

`[paper]` **Transfer from records to interior windows.** At a record $0\le E_t\le t/2$, so the low bits of $u_t$ are a window of the numerator plus an integer offset between 0 and $t+1$. The union over the odd count and the offset is an upper bound on an intersection, so it does not matter that both depend on the trajectory. For an interior window starting at bit $b\ge v$, $E_t<2^v$ changes the window by a carry of 0 or 1. I found no gap in either step.

`[paper]` **The adaptive argument when a closed class has mean zero.** The steps are: only zero-cost cycles in that class, hence bounded scores on a cylinder; finitely many score values below a bound; typical heights $w-dj$ up to time $Fw$ with $F<1/d$; the recursion $t_{i+1}\le(1-Cd)t_i+C(1+r)$ staying below $F$. I found no gap. I did not check the construction of the cheap low word in Section 2 of [finite-state-ranks.md](finite-state-ranks.md) beyond reading it.

`[paper]` **A simplification, and where the deep input is needed.** Write $m=3^i/2^t$ for the multiplier at time $t$. As a function of the free bits $z$, the state $u_t$ has slope $3^s m$. When no low bits are prescribed ($a=0$, $s=0$) the slope at a record is at most one. Then for fixed $(t,i)$ the record bound alone gives that at most $i/(2m)+1$ inputs share a value. The values fill an interval, and as long as that interval is longer than $2^w$, a set of residues modulo $2^w$ of density $\rho$ receives at most a share $O(t\rho)$ of the inputs. Summing over $i$ and $t$ gives the checkpoint estimate with no Diophantine input. `[computed]` [record_multiplicity.py](../claude/boolean/record_multiplicity.py) checks the record bound and the multiplicity bound by brute force. So the Subspace Theorem is needed only while $3^s m>1$, that is, while the value is still larger than the free part can resolve. That stretch exists only because a low word was prescribed.

`[cited]` **The unrestricted case is in the literature.** M. Inselmann, *An approximation of the Collatz map and a lower bound for the average total stopping time*, [arXiv:2402.03276](https://arxiv.org/abs/2402.03276) (2024), Theorem 1.1: for every $\epsilon>0$ the integers $m$ with $(\sqrt3/2)^k m^{1-\epsilon}\le T^k(m)\le(\sqrt3/2)^k m^{1+\epsilon}$ for all $0\le k\le \log_2 m/(1-\log_2\sqrt3)$ have natural density one. Corollary 1.4 gives an iterate below $m^{\epsilon}$. The method pushes sets with polynomially small complement through $m\mapsto T^{\lfloor\log_2 m\rfloor}(m)$. I take that to be the same kind of argument as the one above, but I read only the abstract and the theorem statements, through a fetch tool, and not the proofs. Earlier results: Korec (1994) for every exponent above $\log3/\log4$; Tao, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562), below every function tending to infinity, in logarithmic density. The repository did not cite Inselmann or Korec. It cites Tao in [fixed-depth-syracuse-mixing.md](fixed-depth-syracuse-mixing.md). For the size of the iterates, the continuation theorem with $a=0$ and $\delta=1$ is Inselmann's statement. What I have not seen elsewhere is the thin family: an arbitrary prescribed low word and only $\lfloor\delta k\rfloor$ free bits above it. I did not search for that case beyond these papers.

**Agreement.** Codex's conclusion is that nothing controls the single all-zero completion. Section 2 is the reason in one line: the all-zero completion of a low word is one specific integer prime to three, and every such integer arises this way.

## 6. Where this leaves the question

Three obstructions were on the table when Sal asked for this attempt.

- **Negative inputs have other cycles.** In the wire picture this is the choice of representative in Section 2. A proof must use that the wires hold the nonnegative representative of a residue modulo $3^s$, and that is a statement about size. The Boolean gates do not see it. Only the infinite tail does, and at every tick the tail says the same single thing: the value is a nonnegative integer whose size is the position of the top lit wire. Arithmetic arguments already use exactly that.
- **The general class is undecidable** (`[cited]` Conway 1972; Kurtz and Simon 2007). Everything in Sections 1 and 2 holds for the neighbouring maps where the conclusion fails, so it cannot be what distinguishes $3x+1$.
- **The orbit of a fixed integer must not visit $3 \bmod 4$ too often.** After exhaustion this is asked of an arbitrary integer prime to three. The averaged form is a theorem. The individual form is the conjecture.

Neither attempt weakens any of the three. I do not see a next step in this framing that is not one of the known open problems renamed. The two that come up most directly are the binary digits of powers of three, already for the two inputs at the ends of the window, and the size of sums $\sum 3^{i}2^{k_i}$ with an unbounded number of terms, where Baker's method and the Subspace Theorem give results only for a bounded number.

`[guess]` What would count as progress is a property of an integer $a$ in $[0,3^s)$ that is maintained by the map once no input remains, fails for $a-3^s$, and can be stated without following the orbit. I looked for one in the routes of Section 3 and did not find it.

## 7. Reproducing

Lean 4.29.0 with its bundled Std library, from the repository root:

```sh
set -e
export LEAN_PATH="$(mktemp -d)"
for module in CollatzDescent CollatzRunDescent CollatzDigitEnvelope \
  BooleanStreams BooleanCollatz BooleanExhaustion
do
  lean +v4.29.0 -o "$LEAN_PATH/$module.olean" "$module.lean"
done
lean +v4.29.0 --stdin <<'LEAN'
import BooleanExhaustion
open BooleanMachine
#print axioms state_and_unread
#print axioms wire_is_wrap
#print axioms every_state_occurs
#print axioms exhaustion_window
#print axioms exact_exhaustion
#print axioms exhaustion_values
#print axioms run_bitsOf
#print axioms wires_after_exhaustion
#print axioms post_exhaustion_invariant
LEAN
```

`state_and_unread`, `wire_is_wrap`, `exhaustion_window` and `run_bitsOf` depend on `propext` and `Quot.sound`. The other five also depend on `Classical.choice`. `[computed]` The same build and the same axiom lists were obtained on Linux x86_64 and, from a clean checkout of commit `b7cb0a5`, on the Mac Studio (arm64). On the Studio the full build block of the [README](../README.md), 153 modules including this one, also completes with no output, in 261 s. In the Linux container that block runs out of memory at `CollatzTiltedChecks`, after the 57 modules listed before it have compiled.

The experiments are in [claude/boolean](../claude/boolean). Widths up to 30 for the case analysis, 24 for the diagrams and 20 for the solver were run in a Linux container. The wider ones were run on the Mac Studio, where the timings quoted for them were taken.

```sh
cd claude/boolean
python3 wire_formula.py 24                      # one wire as an expression (needs numpy)
gcc -O2 -o cover cover.c -lm && ./cover 30      # cases on low wires, about 30 s (./cover 38: 9 min)
./cover 28 > cover_28.txt
python3 case_count_model.py 4000 cover_28.txt   # the bound on the cases and its growth, 2 s
g++ -O2 -std=c++17 -o reach reach.cpp
./reach 24 1 22                                 # reachable-set diagrams, about 3 min and 0.5 GB
./reach 26 1 24                                 # 6 min and 2.1 GB
python3 satwidth.py /path/to/cadical 10 24 3600 # SAT; cadical ships with Lean in bin/; width 24 takes 8 min
python3 finite_word_checks.py 200000 20000      # window ends, 15 against -17, the two machines of Section 2
python3 exhaustion_bias.py 20                   # parity after exhaustion
gcc -O2 -o gs_cycles gs_cycles.c && ./gs_cycles 13   # cycles of the truncated machine
python3 record_multiplicity.py 16 32 5          # record bound behind Section 5
```
