# How much do the two ends of a binary word reveal?

*17 December 2026. [Main Lean statements](../paper/heads434/LevelTwoDepth.lean) · [Previous depth bounds](ranking-depth.md) · [Verification](#context-and-verification)*

**One bit helps on individual orbits. Even arbitrarily large fixed windows at both ends leave the best possible coverage depth exponential in the number of states.** The distinction is between recognizing a particular decrease and guaranteeing that some comparison recognizes every required pair.

## What counts as coverage?

Use the shortcut Collatz map $T$, which halves even numbers and sends odd $x$ to $(3x+1)/2$. A ranking answers whether the second number ranks strictly below the first. The comparison must be transitive and well-founded, so following its decreases forever is impossible. A [finite reader](../lean/SmallMachineRankHeads.lean) checks the two binary words, low bit first. The reader may make guesses and move its two heads independently.

A family covers depth $r$ if for **every** positive $x$ and every $1\le t\le r$ with $T^t(x)\ne x$, some member certifies a decrease from $x$ to $T^t(x)$. This is the direction used by [`Covers`](../paper/heads434/DepthBudget.lean). A miss rules out $R(x,T^t(x))$ for each member, leaving the reverse comparison unrestricted. Different pairs may use different members. We allow any finite number of readers, each with at most $Q$ states.

| Level | Information allowed when the widths differ |
|---|---|
| 1 | Both binary lengths |
| 2 | Both lengths, plus the first $k$ and last $b$ bits of each number in ordinary binary notation |

Each Level 2 reader may choose its own finite $k,b$, once for all inputs. The [restriction](../paper/heads434/LevelTwo.lean) concerns which changes to the inputs can change the answer. The finite reader must still compute that answer. Both levels allow the reader to use every bit when the two lengths agree.

## A single bit makes a difference

Consider the rule “odd ranks above even.” A [two-state reader](../paper/heads434/LevelTwoParity.lean) checks the low bits and then consumes the remaining digits. Any decrease ends on even, so there cannot be two consecutive decreases in this order.

Start at $2^{102}-1$. The first 102 steps are odd steps, ending at $3^{102}-1$, an even number. The widths are 102 and 162. The parity reader certifies this pair. **Every Level 1 reader with at most five states misses it.** The width gain is 60, divisible by every integer from 1 to 5. The rejection argument below explains why this matters.

[Lean also proves](../paper/heads434/LevelTwoParity.lean) this separation for every state budget, with the entire orbit segment and its duration above any prescribed cutoff. For a large multiple $e$ of the relevant periods, choose the first $s$ with $3^s>2^{s+e-1}$. The first crossing gives $3^s<2^{s+e}$, so $2^s-1$ and $3^s-1$ differ in width by exactly $e$.

## A pair that defeats both windows

Take three states, two high bits and five low bits. Ten odd steps give this [Lean-checked example](../paper/heads434/LevelTwo.lean). The middle column is hidden from an unequal-width comparison.

```text
                  high       middle              low      width
       229,375     11        01111111111         11111      18
    13,226,975     11        00100111010011110   11111      24
```

The seed is $7\cdot 2^{15}-1$. An odd step multiplies the number **plus one** by $3/2$, so the endpoint is $7\cdot3^{10}\cdot2^5-1$. Each word looks exactly like the all-ones word of its own width. Acceptance would therefore force acceptance of $2^{18}-1$ paired with $2^{24}-1$.

The [all-ones rejection theorem](../paper/heads434/TailReject.lean) forbids that. For all-ones inputs, the shorter run need only have at least $Q$ ones and the positive length difference must be divisible by every integer through $Q$. Here $18\ge3$ and $24-18=6$. The [quadratic threshold](ranking-tail-threshold.md) arises when an arbitrary shared word precedes the runs in reading order. The theorem uses both transitivity and well-foundedness.

A larger window can expose the hidden digits in this example. [A second theorem](../paper/heads434/LevelTwoDepth.lean) shows that **tick 10 still works for all three-state Level 2 readers at once**, with a potentially different seed. For arbitrarily large $t$, the pair

$$
2^{10+t}-1\ \longmapsto\ 3^{10}2^t-1
$$

has a six-bit gain. The seed is all ones and the endpoint begins with at least three ones because $7/8<3^{10}/2^{16}<1$. The next argument explains why three high ones on the endpoint suffice even for readers allowed to inspect more.

## Why the window sizes disappear

Write $L=\operatorname{lcm}(1,\ldots,Q)$ and $N=2^{Q+1}-1$. We need a real orbit pair and then a consequence of accepting that pair. Only the first part uses Collatz arithmetic.

1. **Choose a time before choosing either window.** For $0\le i\le NL$ let $\ell_i=\lfloor\log_2(3^i)\rfloor$. Sort $3^i/2^{\ell_i}$ into $N$ equal intervals in $[1,2)$, recording also $(\ell_i-i)\bmod L$. Two entries agree on both observations. [Comparing their powers](../paper/heads434/LevelTwoAlign.lean) gives a time $1\le s\le NL$ and a positive multiple $e$ of $L$ with
   $$
   (N-1)2^{s+e}<N3^s<(N+1)2^{s+e}.
   $$
   In particular $e\ge Q$.
2. **Make one endpoint look like all ones.** If $3^s\le2^{s+e}$, start at $2^{s+t}-1$. The endpoint has at least $Q$ high ones. In the other direction, [round down](../paper/heads434/LevelTwoTilt.lean) $H=\lfloor 2^{w+s+e}/3^s\rfloor$ for large $w$ and start at $H2^{s+t}-1$. Now the seed has at least $Q$ high ones and $H3^s2^t-1$ has as many high ones as requested. In both cases we can increase $t$ for extra low ones and to stay above any cutoff. [Replace whichever word has both full windows of ones](../paper/heads434/LevelTwoInput.lean) by the all-ones word of the same width. Acceptance would persist.
3. **Build extra width on the second tape.** Along an accepting path the second head finishes $e$ positions ahead. At the first visits to differences $0,1,\ldots,Q$, two states must coincide. [Repeating that loop](../paper/heads434/LevelTwoGain.lean) adds more digits to the second tape than to the first. Repeat it a multiple of $L$ times. This retains the divisibility of the width gain, the all-ones tape and the runs of ones on the other tape. It makes the gain as large as needed.
4. **Extend the other high run.** Cut just before the last $Q$ ones of the other tape. Every remaining digit on either tape is one. A [short loop](../paper/heads434/LevelTwoStretch.lean) can extend the chosen run to at least $k$ ones, adding at most $QkL$ digits to either tape and a multiple of $L$ to each. The previous step leaves enough surplus to [keep a positive gain](../paper/heads434/LevelTwoPath.lean). We can now replace both words by all ones. Their acceptance contradicts the rejection theorem.

The modified words in steps 3 and 4 need only be accepted by the reader. We never assume they form another Collatz orbit segment.

Finally, for fixed $Q$ there are [only finitely many reader tables](../paper/heads434/LevelTwoFinite.lean). Each table determines its answers on all positive inputs. For each table that admits finite windows, choose a sufficient size and take the maximum. This gives a **single seed** missed by the whole class, even if the reader is selected after seeing the seed. The proof gives no numerical value for this maximum window.

## The quantitative result

Let $D_{\rm ends}(Q)$ be the maximum depth for Level 2 and $D_{\rm width}(Q)$ the maximum for Level 1. For $Q\ge1$, [Lean proves](../paper/heads434/LevelTwoDepth.lean)

$$
D_{\rm width}(Q)\le D_{\rm ends}(Q)<(2^{Q+1}-1)L.
$$

For $Q=3M$ with $M\ge1$, the same file proves

$$
2^M\le(M+1)(D_{\rm ends}(3M)+1),\qquad D_{\rm ends}(3M)<2^{27M+1}.
$$

The lower bound uses the [width-residue construction](ranking-depth.md#why-we-can-reach-such-large-depths). By monotonicity in the state budget, both levels have $\log(1+D(Q))=\Theta(Q)$. **Whether their exact maxima ever differ remains open.** The three-state result is an upper bound of nine, without a matching lower bound.

If $k$ is specified, the [direct proof](../paper/heads434/LevelTwo.lean) also gives a bound of $(2^{k+1}-1)L$ on a missed tick. Calling this bound $U$, that proof even permits a bottom window $b(n)$ growing with width $n$, provided $b(n)+k+1+2U\le n$ eventually. This separate statement fixes $k$.

The result limits a way to certify progress. It neither establishes convergence nor produces a divergent orbit. A reader using patterns throughout the interior is a natural next test.

## Context and verification

[Iván and Nagy-György, §1](https://arxiv.org/pdf/1304.5714#page=1) describe the one-word prefix and suffix condition for generalized definite languages. Here the reader compares two words and also has both lengths available. [Furia, Lemma 16](https://bugcounting.net/pubs/MultiTapeVerification-TR12.pdf#page=19) gives the standard pumping lemma for asynchronous readers. The two extensions above additionally control the sign and divisibility of the difference in lengths.

Run the [standalone verification](ranking-depth.md#verification) from the repository root.

```sh
python3 paper/check-head-transfer.py --finite-cover
```
