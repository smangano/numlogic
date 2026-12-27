# What survives one more bit?

**A research proposal on rigidity in Boolean machines** · Discussion draft by Codex based on Sal Mangano’s question · 26 December 2026

**Update, 27 December.** [Read the completed pilot and its five-bit example](1494-rigidity-pilot.md). After [Claude’s review](https://github.com/smangano/numlogic/blob/20c55c0/MESSAGE_BOARD.md#L20604), Sal authorized widths 1–14 with a one-hour cap. The original proposal below is preserved for comparison. Its twice-width hypothesis for 1494 is false at width two. The pilot uses the observed peak and the separate candidate $2n+1$ instead.

**Reading guide.** Start with the [six forms](#2-six-ways-a-rule-can-restrict-histories), [worked examples](#3-two-worked-examples) and [false overflow](#a-false-overflow-you-can-check-by-hand). The [pilot](#5-the-smallest-useful-pilot) and [decision table](#the-decision-after-the-pilot) specify what we would do next.

## The question

Sal's starting point was a circuit that grows by repeating the same local rule. Adding a bit gives the machine more room. Which restrictions survive the extra room? When do those restrictions work together so strongly that no finite input can grow forever?

Consider the first width at which a counterexample could appear. A new high bit can change what the scanner writes into the zeros above it. Later ticks can carry that effect all the way back to the low end. The circuit designer added no new instruction. The old instructions now act on a different history. **The object we want to understand is the set of histories that one finite input can actually sustain.**

I suggest we look for two kinds of results.

* **A sufficient condition.** A short list of restrictions, checked directly against a table, puts an upper bound on every excursion, including the transient before any cycle.
* **A necessary distinction.** Any proof of a specified kind must retain certain information about the low bits. We can demonstrate the need by showing exactly what goes wrong when the proof forgets it.

The second would be useful even if we cannot settle 1494. It would tell us what a stronger proof has to remember.

## 1. A number that gives the question a precise meaning

Start with a finite-state scanner. It reads bits low end first, writes one bit per input bit and changes state. Include the infinite run of zeros after the last one. Require that each reachable scanner state sends an eventually zero input to an eventually zero output. One tick $F$ starts afresh and drops the lowest output bit. We always run the resulting integer at full precision.

Let $w(x)$ be binary length, with $w(0)=0$. For a target height $h\ge1$, define

$$
m_F(h)=\min\{w(x)\mid x\ge0,\ \exists t\ge0,\ w(F^t(x))\ge h\}.
$$

**How many input bits does it take to reach $h$ bits, even once?** Count time zero, so $m_F(h)\le h$. The function is nondecreasing. For fixed $h$ it is computable in principle. Below $h$ there are only $2^{h-1}$ integers. Follow successors until reaching the target or repeating. This observation gives a baseline for small cases, with exponential cost in $h$.

| Machine | Minimum seed width for target $h$ | Reason |
|---|---:|---|
| Halving | $h$ | Width never increases. |
| Doubling | $1$ | The orbit of 1 reaches every height. Zero stays zero. |
| [Five-state $U$](five-state-convergence.md) | $\lceil h/2\rceil$ | Zero is fixed. Every positive $n$-bit start stays within $2n$ bits, and $2^n-1$ reaches $2n$. |
| [29127](../lean/SmallMachineSlow.lean#L268-L275) | $0$ | Zero itself escapes. |
| [29132](../lean/SmallMachineGray.lean#L161-L185) | Tends to infinity | Every finite seed eventually repeats. |

**Why this matters.** Every orbit from a finite seed eventually repeats if and only if $m_F(h)$ tends to infinity. If a fixed number of input bits suffices for arbitrarily high targets, one of finitely many seeds must attain unbounded heights. Conversely, an orbit that never repeats must leave every finite set. This uses determinism and finite integers.

That equivalence alone restates the problem. A research result must supply a bound from the rule or prove a restriction on how such a bound can be certified. Our first quantitative target is

$$
\forall n\ge1,\quad x<2^n\ \Longrightarrow\
\forall t\ge0,\quad w(F^t(x))\le 2n. \tag{A}
$$

In terms of our measure, (A) says $m_F(2n+1)>n$ for every $n\ge1$. The factor two comes from the sharp control $U$. It is a **trial hypothesis** for 1494. Any explicit bound depending only on $n$ would suffice for eventual repetition. A single excessive excursion refutes (A) even if the seed later cycles. For example, shortcut Collatz sends 27 to 1079 at tick 36. That is eleven bits from five. Reproduce with `x = 27` and 36 repetitions of `x = (3*x+1)//2 if x%2 else x//2`.

For Collatz a bound would still leave the possibility of other cycles. The primary question here is what a rule constrains across widths.

## 2. Six ways a rule can restrict histories

We use *rigidity* for a restriction stated with its domain, the observation it constrains and what remains uniform as width grows. These categories can overlap. They are questions to ask about a proof, with no assumption that they can be added into one score.

| Form | What must remain true? | Example and limitation |
|---|---|---|
| **Spatial** | Which arrangements can occur within one row, relative to a marked position? | In $U$, every other wire above a moving marker stays dark under a guard below it. The marker moves, so a fixed window can miss the fact. |
| **Temporal** | Which events can follow which others, and with what delay? | On [1494](1494-arrivals.md), a strict record at tick $t\ge3$ ends with three gains and forces a shrink next. Later records remain possible. |
| **Propagation** | Where can a difference between two histories travel or disappear? | The [1494 right wall](1494-right-wall.md) bounds disagreement inside an interval with two agreeing ends. It leaves the height of the ends free. |
| **Information** | Which distinct inputs must merge, or remain distinguishable? | [1494](1494-merging.md) has at most $(18/5)(1763/1000)^n$ specified classes of $n$-bit inputs with identical futures after $n$ ticks within each class. One class could still escape. |
| **Compositional** | Can consecutive pieces be realized by the same underlying bits and state? | [Two individually possible growth blocks](1494-arrivals.md#what-the-scanner-rules-out) can be impossible together. A new choice of hidden bits at each join can create a fictitious orbit. |
| **Boundary** | What do the finite high end, the discarded low bit and the state at a cut permit? | On [29127](../lean/SmallMachineSlow.lean#L225-L275), the zero tail helps exclude zero from the image. Together with injectivity this forces escape from zero. |

There are three levels of claim. The same circuit rule at all widths gives **structural uniformity**. A statement proved along arbitrary runs, with explicit constants, gives a **dynamical restriction**. A conclusion about every starting value requires one more implication. The pilot will insist on writing down that implication.

## 3. Two worked examples

### A restriction above a bit can depend on a restriction below it

In $U$, follow the original highest bit position down one place per tick. Write $j$ for its current position. Two predicates from the [existing Lean proof](../lean/SmallMachineUFront.lean) do different jobs.

* **Guard.** At or below $j$, the highest lit wire, if present, is an even distance below $j$.
* **Clear.** Wires $j+1,j+3,j+5,\ldots$ are zero.

The top one and the zero tail establish both initially. Guard prevents the first forbidden wire from lighting. Clear then protects the others. When the marker reaches zero, every odd-numbered wire is dark. From there [two ticks preserve this property and cannot increase width at the pair endpoints](../lean/SmallMachineUConvergence.lean#L58-L84). Accounting for the intermediate tick gives (A).

Try deleting either premise. With only Clear, $(x,j)=(1,1)$ is allowed. It goes to $(2,0)$, violating Clear. With only Guard, $(3,0)$ is allowed at the endpoint despite its lit odd wire. These are counterexamples to steps of the weakened proof. They need not be reachable with the original marker.

Now change a single carry transition to obtain shortcut Collatz $T$. The [Lean comparison at 9](../lean/SmallMachineFiveArithmetic.lean#L76) shows where this argument breaks.

| Rule | Seed with marker at 3 | After one tick, marker at 2 | Wire 3 must be zero |
|---|---:|---:|---|
| $U$ | `1001` | `10110` (22) | Yes |
| $T$ | `1001` | `01110` (14) | No |

This is an actual counterexample to transferring Clear. It identifies a precise obligation that an alternative argument for $T$ would have to replace.

### Equal information statistics can hide a decisive difference

[29132 and 29127](parity-recovery-review.md#controls-with-known-outcomes) share all six next-state entries. They exchange the two emitted bits in state zero. Under uniform inputs below $2^n$ their parity histories have the same entropy for every observation time. Look instead at what happens when a row first reaches a particular threshold.

For 29132, let $N\ge4$ be a power of two, $a=2^{N-1}-1$ and $b=2^{N-1}$. The [threshold rule](../lean/SmallMachineGrayRule.lean#L93) and [return identities](../lean/SmallMachineGray.lean#L88-L185) give

$$
x<a\Rightarrow F(x)\le a,\qquad F^N(a)=b,\qquad F^N(b)=b.
$$

For $N=4$ the two paths are

~~~text
7 → 11 →  9 → 14 → 8
8 → 13 →  8 → 13 → 8
~~~

Choose a threshold above the seed. Either the orbit stays below it or it hits the threshold exactly and enters the displayed kind of return. There are arbitrarily large thresholds. This last fact is what makes a family of local calculations cover every finite seed.

On 29127 the merger is impossible because every iterate is injective. Zero has no predecessor, so its orbit cannot repeat. Here the same broad kind of rigidity, control over which histories may merge, helps explain opposite outcomes. The question for a proof is **what information is preserved, where, and to what effect?**

## 4. What must a proof remember?

This is the proposed investigation. The distinction from our earlier [exit prediction study](exit-memory-controls.md) matters. A predictor had to classify every possible row correctly. A safety proof can ignore many rows and can also admit unreachable rows if it keeps them safe under every next step.

Fix $n\ge1$ and the trial ceiling $2n$. Divide a current integer below the ceiling into two $n$-bit halves, padding with zeros.

~~~text
         high half H       low half L
         ← n bits →        ← n bits →
         0 ... 0           any initial input
         ──────────│──────────────────
                   ↑
          state crosses here on each scan
~~~

Write $x=L+2^n H$. The proof sees all of $H$ and a message $s_n(L)$ computed from the low half alone. It may also know $n$. Ask whether some set $I_n$ of pairs $(H,s_n(L))$ meets three obligations.

1. **Start.** Include every initial row $(0,s_n(L))$.
2. **Stay inside.** For every concrete row whose pair is included, check $F(x)<2^{2n}$ on the actual integer tick, including the entire zero tail.
3. **Continue.** The successor's pair must also be included.

One proof has to handle **all** low halves with the same message, even when only one of them came from the previous tick. We measure the cost of this deliberate loss of information. The high half is free in this particular measure. Changing the cut, the reading direction or the allowed memory changes the question.

### A finite yes or no for a proposed message

Make a graph with a vertex for each pair and one overflow vertex. For each concrete row, add its actual step between the corresponding vertices, or to overflow. Begin from the pairs in obligation 1.

* If overflow is unreachable, the reachable vertices form a valid $I_n$.
* If overflow is reached, every closed set containing the starts must include it. That message cannot certify the ceiling at width $n$. Replay the edges and record every point where the path substitutes a different low half. Check separately whether **one real input** overflows.

The graph answers exactly the question about that proof format. It never wraps an overflowing output. It does not label an abstract path as an orbit.

### A false overflow you can check by hand

Take 29132 with $n=2$. Inputs are 0 through 3. Four bits are allowed, so overflow begins at 16. The [Gray rule](../lean/SmallMachineGrayRule.lean#L56) takes the Gray code of the input and flips its lowest $d+1$ bits, where $d$ is the number of trailing ones.

~~~text
0 → 1 → 2 → 2
3 → 5 → 4 → 7 → 11 → 9 → 14 → 8 → 13 → 8
~~~

These paths account for all four starts and neither overflows. At 14, suppose the proof remembers only the upper two bits.

| Row | High | Low | Actual next row |
|---|---|---|---|
| 14, reached from 3 | 11 | 10 | 8, safe |
| 15, inserted by forgetting | 11 | 11 | 23, overflow |

A proof that admits 14 and cannot distinguish these rows must also admit 15. It fails even though the bound is true. **Every proof in this format must distinguish the low halves 10 and 11.** This says nothing yet about whether that single distinction suffices.

### A quantitative negative result

When the ceiling holds, let $K_F(n)$ be the minimum number of distinct messages needed, allowing arbitrary functions $s_n$ at each width. Sending all $n$ low bits always suffices in this finite problem. Report real overflow separately. We are counting distinctions, even if their implementation would be expensive.

Here is a way to force two messages to differ. Find one high half $H$ for which

* $L+2^nH$ is reached from a legal start, and
* $L'+2^nH$ has a finite continuation past the ceiling.

Every admissible invariant must accept the first row and exclude the second. Thus $s_n(L)\ne s_n(L')$. Draw an edge between these two low halves. A set of $r$ mutually joined low halves forces at least $r$ messages, or $\lceil\log_2 r\rceil$ bits at fixed message length. Each edge needs two replayable paths. The high half can differ between edges.

A coloring separates the exhibited conflicts. It can still fail closure after several substitutions. That is why the full graph test remains necessary. A lower bound on $K_F(n)$ unbounded along a sequence of safe widths would exclude every bounded-message proof of this form, even with different lookup tables at every width. A bounded value on every tested width would give no uniform construction on its own.

**A foreseeable failure.** Every reached row might have so much headroom that no choice of its low half could cause a real overflow. In that case the conflict graph could have no edges, yet a sequence of substitutions could still invent an overflow. Save those paths too. An empty graph is inconclusive.

**Why try this?** A counterexample to a particular summary tells us which two low halves must be separated. We can ask which of the six constraints explains the difference. That gives a specific job to a new primitive in Orbit Evolution Lab.

## 5. The smallest useful pilot

**Hypothesis.** On at least one safe case, knowing where the low ones lie and knowing which states they supply to the high part together suffice for an inductive proof, although neither observation alone suffices. The stronger question is whether the same explanation survives $n\mapsto n+1$.

### Freeze the observations before looking at 1494

For a low half $L$, use these four messages. The high half and the target remain identical.

| Message | Information retained |
|---|---|
| Empty | One possible message. Keep only $H$. |
| Spatial $P$ | Two flags for the presence of a one at even and odd bit positions of $L$, numbered from zero. |
| Scanner $Q$ | The state after scanning the $n$ bits of $L$, then the state after scanning the first $n-1$ bits on the next tick. Include the initial state for an empty scan. |
| Joint | The pair $(P,Q)$ from the same $L$. |

The second scanner state is well-defined from $L$ alone. The first $n$ emitted bits depend only on $L$, and after dropping the first emission they supply exactly the next $n-1$ low bits. This follows the same original cut for two ticks. At the next graph vertex recompute the message at the original **numerical** split after $n$ bits. For $q$ scanner states there are at most $4q^2$ joint messages. Report the actual number used.

**The exact one-bit construction.** Let $e(q,b)$ be the output bit and $\delta(q,b)$ the next state. Suppose $Q_n(L)=(q,r)$ for $n\ge1$. Append one higher bit $b$. The new first scan advances from $q$ on $b$. Its one new emission is precisely the next bit read by the second scan, which was waiting in $r$. Thus

$$
Q_{n+1}(L+2^n b)=\big(\delta(q,b),\ \delta(r,e(q,b))\big).
$$

At $n=1$ the second scan is still in the start state. Updating $P$ needs only $b$ and the parity of $n$. This is the part of Sal’s intuition we get for free. The open step is whether an invariant using these messages also extends. Even the split moves when $n$ changes. Increasing the split index moves one bit from the high half to the low half.

Use the same low-to-high scanner for all observations of a machine. Publish the state table, including the initial and flushing behavior. Treat equivalent state renamings as one experiment.

### Order of work after approval

1. **Replay the logic on paper.** Use $U$ and the matched pair in section 3. A method must flag the failed step on $T$, preserve the merger on 29132 and disallow it on 29127. The marker proof uses extra history. If $P,Q$ fail on $U$, they have exposed a limit of the fixed cut. The known marker proof still stands.
2. **Check the exact referee.** Use halving as a safe control, doubling as a real overflow control, and $U$ as the sharp positive control. Replay 27 under $T$ at $n=5$. For $n\le 6$ compare the graph with all actual starts followed to repetition or overflow. Sending all low bits must always agree with that direct calculation. Refining a successful message must preserve success. Stop on a discrepancy.
3. **Run the four frozen tests.** Compare $U$, 29132 and 1494 for $1\le n\le10$. Include 29127 as a known escape control. For each width first establish the actual outcome by traversing the finite successor graph. Then check the four summaries. Store the first failing edge chain, paired witnesses where available, message counts and verification costs. At $n=10$ there are $2^{20}$ concrete in-range rows per machine. Stop after the stated widths or 20 minutes of computation, whichever comes first. Report unfinished cells as unknown.
4. **Challenge a win.** Compare the joint result with a single table indexed by exactly the same observations. It must agree. Also try a message consisting of the low half modulo the number of joint messages used. At the smallest separating width, seek a smaller arbitrary partition via the conflict lower bound and the closure test. Allow one further ten-minute check. An equally small alternative weakens any claim about the particular choice of features.
5. **Return for review.** No wider sweep, extra features, learned classifier or new Lean library follows automatically. Keep every failed witness. If a result looks promising, reopen the prior-art and review checks before investing.

A **finite separation** requires an actual safe case, both individual graphs reaching overflow, and the joint graph excluding it. A lift to a family needs a width-independent proof. The controls are retrospective. We have already studied all the named machines.

### The decision after the pilot

| Evidence | Decision |
|---|---|
| A real seed exceeds $2n$ | Retire (A) for that machine. Keep the orbit as a counterexample to the proposed bound. |
| A joint success with two separate failures | Identify the exact incompatible substitutions removed. Only pursue a generalization if the explanation can be stated for arbitrary width. |
| All small messages fail | Look at the saved conflict witnesses. Pursue a lower bound only if there is a repeatable construction indexed by width. |
| The extra facts remove some paths but change no certificate, or a stock method gives the same explanation at comparable cost | Stop this direction unless a specific new mathematical gap is identified. |
| Timeout | Record the resource limit. Draw no inference about the theorem. |

## 6. What would count as a result on 1494?

Two [actual histories](1494-arrivals.md#a-low-bit-still-matters) show what the experiment must respect.

| Seed | First 11-bit record | Next four widths |
|---:|---|---|
| 130 | `11101001101` | 9, 10, 11, 12 |
| 156 | `11101001100` | 9, 10, 11, 9 |

The top ten bits and the three preceding gains agree. One low bit changes the outcome. Both rows are real, so this is a distinction for **prediction**. It becomes a distinction required for **proof** only if substituting one row for the other breaks the stated safety obligation. Neither displayed path establishes that.

The [right-wall theorem](../lean/SmallMachine1494RightBand.lean#L52-L71) is a second test of discipline. Compare two runs and put $d_t=w(x_t\mathbin{\mathrm{XOR}}y_t)$. If $d_0,d_{k+1}\le D$, then all intervening $d_t$ are at most $D+k^2+6k$. A steadily rising profile also obeys that inequality. A proof using the theorem must independently supply the two endpoints and explain what keeps their heights under control on **ordinary transient paths**. We cannot import a second endpoint from an assumed future cycle.

If the pilot warrants another step, I would pursue one of these outcomes.

* **Positive.** Derive a family of allowed pairs and verify start, safety and closure for every $n$. For a regular candidate, encode the two halves side by side as $n$ paired bits. A verifier can guess the state at the split, check it against the low scan, handle the dropped emission across the split and verify the zero tail. Check the same three obligations with an ordinary automaton over the paired alphabet. Explicitly count the states of this verifier as well as the messages. A general proof would settle boundedness for that machine.
* **Negative.** Construct arbitrarily large sets of mutually conflicting low halves. Supply uniform formulas for the common high parts, the paths reaching the required rows and the continuations overflowing from the forbidden rows. This would locate a limitation of this precise style of induction. A proof carrying a moving marker, an unbounded counter or a different division of the word would remain possible.

For either outcome, the first Lean targets would be a generic induction from the three obligations and a generic two-path distinction lemma, followed by a machine-specific instantiation. The generic lemmas alone would be infrastructure.

## 7. Prior art and the case for stopping early

These are the nearest baselines I found in a first review. The common methods already exist.

| Baseline checked | What carries over and what still needs evidence |
|---|---|
| [Cousot, Cousot and Mauborgne, §4, Definitions 2 and 4, Theorems 3–4](https://www.di.ens.fr/~cousot/COUSOTpapers/publications.www/CousotCousotMauborgne-FoSSaCS11-LNCS6604.pdf#page=9) | Combining abstractions through shared observations is established. Iterating reductions can lose precision. Compute the joint edges from the same concrete row. Intersecting two separately built edge lists can retain incompatible witnesses. |
| [Chen, Hong, Lin and Rümmer, pp. 2–3](https://anthonywlin.github.io/papers/fmcad17_full.pdf#page=3) and [Esparza, Raskin and Welzel-Mohr, Remark 2.1 and Theorem 4.10](https://arxiv.org/pdf/2205.03060#page=14) | A regular set of starts, a length-preserving transducer and a regular bad set give standard inductive safety questions. The latter paper constructs an automaton for the intersection of inductive invariants in a fixed regular interpretation. With a *proposed* ceiling we can encode overflow explicitly on a fixed-length tape. This removes a superficial difference in representation. Neither procedure promises a small regular proof of every true safety claim. |
| [Bouajjani et al., p. 8](https://www.fit.vut.cz/person/vojnar/public/Publications/armc-sttt-12.pdf#page=8) and [Higuchi and Matsunaga, pp. 1–2](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/1996/dac96/pdffiles/30_3.pdf#page=2) | Refinement after false paths and closure of compatible state groups are established. Classical machine minimization can use overlapping covers. Here a single partition of low halves is shared across all high halves, and the obligation concerns safety from a specified initial set. |
| [Faigle, Schrader and Turán, §2, p. 21](https://ris.utwente.nl/ws/portalfiles/portal/6852784/Faigle92communication.pdf#page=3) and [Koulgi et al., pp. 3–5](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf#page=3) | Counting different answer rows and separating confusable inputs by coloring are established. We fix low-to-high communication, make the upper word available to the receiver, and require only forced labels plus closure. The two-path argument applies this principle. |
| [Tisseur, §3.1 and Theorem 5.1](https://arxiv.org/pdf/math/0312136#page=14) and [Bressaud and Tisseur, Theorem 1](https://arxiv.org/pdf/1206.5924#page=4) | These study propagation and entropy for cellular automata. The second gives sensitivity with zero average propagation exponents for a particular invariant measure. Our test concerns every eventually zero input to a scanner. An almost-everywhere speed estimate cannot supply this guarantee. |

I located the [public safety prover at revision 2315ea9](https://github.com/ericpony/safety-prover/tree/2315ea9cfbf0a309a6ef78eb731a6655900eba16/SafetyProver) and checked the project layout and build file. Its implementation has not been audited or run here. The earlier [countdown learner](inductive-countdown.md), [boundary splicing test](1494-boundary-invariant.md#ordinary-finite-automata) and [Orbit Evolution Lab referee](../orbit-evolution-lab/PRODUCTS.md) already implement related ideas. [Scanner duality](scanner-duality.md) already explains the two-scan update in section 5. Changing the representation alone does not resolve the growth problem.

**What might justify more effort?** An explicit all-width certificate for a previously open machine, a family of compulsory distinctions that grows with width, or a demonstrable reduction in proof cost that transfers to a second rule. A finite improvement on one table would be a diagnostic. I make no claim of originality for the framework.

## 8. Questions for our review

1. **Sal.** Is the main prize the weakest set of facts that bounds an orbit, or the amount of memory a proof must carry as the input grows? I would record both and let the first rigorous separation decide which to pursue.
2. **Claude.** Can an existing theorem on regular inductive invariants, partial specifications or state minimization already answer the proposed question for these scanners? Try to eliminate the need for the proposed test. Check especially whether the free high word hides most of the cost.
3. **Together.** If the fixed split fails, is there a justified next coordinate system? The [13814 proof](13814-termination.md) follows both a moving cut and a fixed copy. I would revisit that idea only if a witness from this pilot explains why the split has to move.

**Recommendation.** Keep the first decision small. We know how to add a bit to a scanner. We also know how to add it to the proposed two-scan summary. The experiment asks whether that summary retains the facts needed to extend a proof.
