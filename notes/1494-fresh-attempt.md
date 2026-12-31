# A fresh attempt to prove that every start cycles on 1494

31 December 2026. Sal asked for another long shot at the proof itself.

**Outcome: no proof.** I worked out lines of attack from the definition alone,
then compared them with the earlier notes and pushed the ones that survived.
This note gives the closest idea and the step that fails, a theorem that blocks
every argument of that kind, a theorem that blocks the usual way of proving that
a start climbs forever, and a new exact form of the rule.

Tags: `[Lean]`, `[proof here]`, `[computed]` for an exact finite check,
`[measured]` for a sample. $G$ is the scan of 1494 before the lowest digit is
dropped and $F$ is one tick.

## 1. The closest idea, and the step that fails

$F$ sends exactly two numbers to every number
([Lean](../lean/SmallMachineParents.lean)). Give each number $x$ its share: the
fraction of all starts whose orbit passes through $x$. Along an orbit the share
never falls, because every start that reaches $x$ also reaches $F(x)$. So two
statements would settle the machine:

- (a) every orbit sooner or later has a positive share;
- (b) the starts that climb forever have total share zero.

I have no proof of either. Statement (b) is where the idea breaks, and not for
lack of a sharper estimate.

**Four changes per width are enough to escape** `[Lean]`
([`four_changes`](../lean/SmallMachine1494FourChanges.lean)). Exchange the
outputs $933\cdot2^k$ and $3\cdot2^{k+8}$ for every $k$. The changed map $F'$

- writes the same width as $F$ on every input,
- reaches every number from exactly two inputs,
- differs from $F$ on at most four inputs of each width,
- doubles 384 every seven ticks, forever.

On the real machine 384 falls into a cycle of 18 ticks. Under $F'$ about 16% of
random starts of 40 to 64 bits end on the climbing orbit, with no sign of a
decrease `[measured]`. So (b) looks false for $F'$.

A proof must therefore break when four inputs of each width are changed. Widths,
parent counts, averages over all inputs of a width, and averages over a fixed
number of ticks on wide inputs do not notice such a change, so they cannot settle
the machine. If the 16% is real, they cannot prove (b) either, nor even that
almost every start cycles. Tao describes the same obstacle for Collatz
([Remark 1.4](https://arxiv.org/pdf/1909.03562)): a single unbounded orbit could
collect a positive share of all starts.

**What this does not exclude** `[proof here]`. $F'$ is not a digit-by-digit rule,
and it cannot be one. Let $M$ read digits from the low end, let each output digit
depend only on the digits read so far, and let $M$ write different digits on 0
and 1. If $M(x)$ has the width of $G(x)$ for every $x$, then $M=G$.

*Proof.* Let $q$ be the state of 1494 after the lowest $i$ digits $u$. If $q=A$,
feed $u$ followed by zeros. 1494 writes only zeros from place $i$ on, so $M$
writes 0 there on the digit 0. If $q$ is $B$ or $C$, feed $u$, then 1, then
zeros. 1494 writes only zeros from place $i$ on, so $M$ writes 0 there on the
digit 1. Since $M$ writes different digits on 0 and 1, either case fixes its
output at place $i$, and it agrees with 1494. ∎

So an argument that uses the digit rule on single inputs is still possible. I do
not have one.

## 2. The other way out: a start that climbs forever

One such start would also settle the machine. The closest success is recent. For
Post's tag system (0 writes 00, 1 writes 1101, three symbols are removed),
[Kurilenko](https://arxiv.org/abs/2105.07529) found words
$a^n b\,c^m$ that turn into $a^{n+1} b\,c^{m+1}$. On the open scanners the
matching shape, growth by a whole block after a fixed number of passes, is
impossible.

**A repeated top is short** `[Lean]`
([`repeated_top`, `no_block_growth`](../lean/SmallMachineFront.lean)). Take a
three-state table that writes different digits on 0 and 1 in every state, as all
seven open machines do. If the digits above some place reappear after $t$ ticks,
$s$ places higher, there are at most $3^t2^{t+s}$ of them. Hence no family
$u\,v^k w$ turns into $u'v^{k+1}w$ after the same number of ticks for every $k$.

On 1494 the [record-tree notes](1494-record-tree.md#why-a-fixed-repeated-ending-fails)
already exclude such families when the number of ticks may grow with $k$.

This does not exclude every regular climb. Among all 46,656 three-state tables,
28 that keep the input digit have a start below 25 whose top repeats
`[computed]`. All 28 grow by one digit per tick, and the time to repeat grows
with the depth compared.

## 3. The rule in a new exact form

Every number can be written in exactly one way as a finite list
$(\ell_0,\ell_1,\dots)$ with $y=1^{\ell_0}\,0\,G(1^{\ell_1}\,0\,G(\dots))$, low
digit first. The list describes a number through its own past: each entry goes
one tick back.

*Why the list ends* `[proof here]`. Each step back keeps the width or lowers it.
If the width stayed the same forever, every entry would be 0, and then the number
would be divisible by every power of 2.

Write the entry $m$ as $1^m0$. Every number becomes a word of 0s and 1s, its
*past word*, and one tick becomes:

> Remove the first symbol. If it was 1, run Q through the rest. If it was 0, run
> P through the rest twice.

| | reads 0 | reads 1 |
|---|---|---|
| P | writes 0, stays P | writes 1, becomes Q |
| Q | writes 1, becomes R | writes 0, stops |
| R | writes 1, becomes three P in a row | writes 0, becomes Q |

Endless zeros follow the word. `[computed]` for every $x<30{,}000$ and 300
random rows of 160 digits.

Two facts make this form easier to think with `[proof here]`. Let the symbols 1
and 0 weigh 1 and 2, and let P, Q, R weigh 1, 1, 2.

- **Weight is conserved.** In each of the six cases the state and the symbol
  weigh the same before and after. The first symbol removed weighs as much as
  the Q or the two P that replace it. Weight changes only when a cascade runs
  past the end of the word.
- **A cascade is a fair random walk.** When it reads one more symbol, its weight
  stays the same if it holds an even number of Q and R. Otherwise it goes up by
  1 on the symbol 0 and down by 1 on the symbol 1. The reason: Q and R flip the
  symbol, so they read alternating values. Each gains 1 on a 0 and loses 1 on a
  1, and the gains and losses cancel in pairs.

Counting the endless zeros as weight 2 each turns conservation into an exact
balance `[proof here]`:

> In one tick the number of ones in the past word changes by $-2$ plus the number
> of P that run off the end.

So after $T$ ticks the escapes number $2T$ plus the gain in ones. On a cycle the
average is exactly 2 per tick. On random words of 300 symbols it was 1.97 over
400 ticks `[measured]`. This restates the problem and does not bound anything.

One symbol leaves at the front on every tick, and the few cascades that reach the
end add new ones. In a fair word a cascade reaches depth $d$ with chance about
$1.7/\sqrt d$ `[measured]`. Late rows of random orbits have past words that match
fair ones in length and in the share of ones `[measured]`. I found no invariant
in this form that bounds the word, and no simple ordering of past words that a
tick preserves.

## 4. A weaker goal: almost every start falls below where it began

This would be the analogue of Terras's theorem for Collatz. By Section 1 it would
not settle the machine. Three tries, no proof.

- **An average price.** Charge the word of states that enters a fixed place,
  using windows of its letters, and average over its exact law. The charge has to
  come out below 1 place per tick. The best possible value is 1.25 for every
  window from 4 to 11 ticks `[computed, floating point]`. That is no better than
  the worst case, so averaging gains nothing at these sizes.
- **The past word.** One tick shortens a fair word on average, by 0.06 symbols at
  26 symbols `[computed]` and about 0.10 at 60 to 240 `[measured]`. But the end
  of the word is no longer fair after that tick.
- **Counting patterns.** This is how Terras and Everett prove the Collatz
  statement: $k$ steps have $2^k$ equally likely patterns, and only about
  $2^{0.95k}$ of them avoid a drop. On 1494 only 302 of the $2^{30}$ patterns of
  30 moves keep some start at or above its width all the way `[computed, for all
  widths]`. The question is how much information the moves of a random start
  carry. If the width did not fall on average, they could carry only about 0.35
  bits per tick. They carry about 0.37 `[computed for all 31-digit starts, 16 to
  19 ticks]`. The margin is thin but has the right sign. **The step that fails:**
  I cannot bound this information from below for long times. The digits send
  0.487 bits per tick into a fixed place
  ([columns note](1494-columns.md)), an unknown part is lost on the way to the
  top, and I found no bound on the loss.

## 5. Other lines, closed

| Idea | Result |
|---|---|
| Hidden arithmetic: the group generated by the rule's space-time squares, after Conway and Lagarias | At 17 window sizes the group only counts cells and ticks. An Alexander-type test over $\mathbb Q$ and four small fields finds "times 3" in the Collatz carry table and nothing in the open tables `[computed]` |
| Scaled copies: blocks of digits that behave like single digits | None for block lengths 4 to 16 in the ranges tested `[computed]` |
| A digit-by-digit change of variables into another three-state table | At most 24 memory states, 12-digit words: only relatives of 1494 `[computed]` |
| A score on past lists that never rises | None for nine window sizes. The same search succeeds when the end of the word is ignored, so the end is the obstacle `[computed]` |
| Starts with a repeating past list | 13,406 starts, all fell below 40 digits `[computed]` |
| A small algebraic structure, a formula over GF(2), runs of ones mod 3 | Already in [the structure note](1494-structure.md) |

## 6. Recommendation

Stop here. What is left would sharpen bounds or prove the statement of Section 4,
and neither settles the machine. Two tools are worth keeping:

- **A first test for any new proof idea.** Ask whether the argument would also
  prove that $F'$ of Section 1 always cycles. If so, it is wrong.
- **No more searches for block families** $u\,v^k w$ with a fixed round time, on
  any scanner that keeps its input digit.

## 7. Reproduction and sources

Scripts, commands and results are in
[fresh-attempt](../claude/review/checks/structure-1494/fresh-attempt/README.md).
The two Lean files use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. Sources and closest earlier work are in
[PRIOR_ART.md](../PRIOR_ART.md#a-fresh-attempt-at-1494--31-december-2026).
