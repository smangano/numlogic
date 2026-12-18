# What an individual orbit can do at 511 modulo 512

Let $T$ be the shortcut Collatz map, which takes an odd $n$ to $(3n+1)/2$. Nine successive odd inputs identify the class $S=\{n:n\equiv511\bmod512\}$. Write $\tau(n)$ for the number of **ordinary** steps to first reach 1, allowing infinity. The previous density argument put a positive fraction of each sufficiently large binary interval of $S$ into $F=\{n\ge1:\tau(n)\le10.46\ln n\}$. We now ask whether a *particular orbit* from $S$ must find a member of $F$. [Previous result](fast-entry-residue-classes.md) · [Claude's re-entry analysis](../claude/lenses/README.md)

## A return that misses every fast member of the class

The orbit of **37,375** reaches 1 and visits $S$ exactly twice, including its initial value.

| Member of $S$ | Ordinary clock at visit | Ordinary steps still needed to reach 1 | $10.46\ln n$ |
| ---: | ---: | ---: | ---: |
| 37,375 | 0 | 261 | 110.13 |
| 18,943 | 32 | 229 | 103.02 |

The second visit comes 20 shortcuts after the first. Lean checks all visits up to arrival, the first hitting times, and closure of the cycle for all later clocks. The additional states skipped by the shortcut map are even, so they cannot add a visit to $S$. Both deadlines are below 176 even using just $n<2^{16}$, $\ln2<1$, and $10.46<11$. Thus this orbit never visits $S\cap F$, including in any finer class inside $S$. A smaller example, 2,559, reaches 1 in 115 ordinary steps without returning to $S$ at all. [Lean witnesses](../lean/CollatzReentryWitness.lean)

## The countdown on one repeated route

Consider the itinerary of nine odd shortcuts followed by one even shortcut. Its starting residue is $511\bmod1024$. If $y=T^{10}(n)$ after one such block, direct evaluation gives

$$1024y=19683n+19171.$$

Set $H(n)=18659n+19171$. Then $1024H(y)=19683H(n)$. Since 19,683 is odd, the exponent of 2 dividing $H$ drops by exactly ten. An integer starts this block exactly when $1024\mid H(n)$. The number of consecutive copies on the orbit of a particular $n$ is therefore

$$\left\lfloor \frac{v_2(18659n+19171)}{10}\right\rfloor,$$

where $v_2(m)$ counts the factors of 2 in $m$. This is finite for every positive $n$, even while the orbit values grow from one copy to the next. Every finite number of copies occurs for arbitrarily large positive seeds. Leaving this route still permits a later return by a different route. [Lean proof of both directions](../lean/CollatzNineOddCircuit.lean)

For changing run lengths, write a run's starting value as $2^j q-1$ with $q$ odd. After $j$ odd shortcuts and $e\ge1$ halvings, write the next odd start as $2^b r-1$ with $r$ odd. Clearing denominators gives the exact relation

$$2^{b+e}r=3^jq+2^e-1.$$

In particular $3^j+2^e\le2^{b+e}$ forces $r<q$. From any run with cofactor $q$, this condition can hold on at most $q-1$ consecutive links. The easier condition $2^b\ge3^j$ also forces a drop. These give a restriction even if the run lengths change at every visit. Outside the stated range the cofactor can increase. Starting from 511 gives $q=1$, then $9,841=2\cdot4,921-1$ after nine odd shortcuts and one halving. [Lean proof for variable runs](../lean/CollatzReentryCofactor.lean)

## Why the unrestricted target recovers the full conjecture

Allow the fast seed to be anywhere on the orbit. Since $1\in F$ and every member of $F$ reaches 1, eventual entry into $F$ is equivalent to convergence for any individual positive start. The further restriction to starts in $S$ might appear to simplify the universal statement. Kenneth M. Monks proved in 2006 that every nonconstant arithmetic progression is sufficient for Collatz. Here the following explicit paths establish the reduction locally, even if the initial odd run must end after **exactly** nine steps. [Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) · [Independent formalization of the general theorem](https://github.com/tcosmo/Monks2006_lean)

Take any positive target $y$ with $3\nmid y$. Choose $1\le t\le13122$ so that $2^t y\equiv-1\bmod3^9$. The powers of 2 cover all units modulo $3^9$. Lean finds a suitable exponent by lifting one ternary digit at a time. Write $q=(2^ty+1)/3^9$. This is positive and odd. Then

$$a=512q-1\ \xrightarrow{\ 9\ {\rm odd\ shortcuts}\ }\ 19683q-1=2^t y\
\xrightarrow{\ t\ {\rm halvings}\ }\ y.$$

In particular $a\equiv511\bmod1024$. Removing the initial factors of two and taking one odd shortcut brings any positive orbit to a value prime to three. Thus, if any positive orbit fails to reach 1, a seed in the exact-nine class inherits that failure. Lean checks the resulting equivalence for **any** target set that contains 1 and whose members reach the trivial cycle. The bound 13,122 concerns the path **from a constructed ancestor to a prescribed target**. It gives no forward deadline from an arbitrary member of $S$. [Lean reduction](../lean/CollatzMersenneReentry.lean)

**Arbitrarily many actual returns can precede the same future.** Choose $t$ modulo one additional power of three so that $2^ty+1$ is divisible by $3^{10}$. Then $3\mid q$ and $a\equiv2\bmod3$, so $a$ itself can serve as the next target of the construction. For any $k$ and any fixed positive $y$ prime to three, Lean constructs a single trajectory with $k$ exact-nine excursions followed by that very $y$. There are no intermediate visits to $S$ on any constructed excursion, and each lasts between 10 and 39,375 shortcuts. For example, taking $y=511$ gives $k$ genuine returns ending at 511. Taking $y$ on a hypothetical nonconverging orbit would give $k$ excursions avoiding $F$ throughout. The starting seed may depend on $k$. [Excursion construction](../lean/CollatzMersenneReentry.lean)

## A density target that would suffice

There is a quantitative consequence if one imports Mazur's fixed-target predecessor theorem. It states that each positive target prime to three has a set of predecessors of positive lower density, whether or not the target reaches 1. The local audit rebuilt the released proof and checked its implication for our exact-nine density criterion in Lean. [Reproduction and statement comparison](../paper/mazur-audit/README.md) · [Mazur, statement and formal artifact](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html)

Suppose a counterexample exists and take a target prime to three on its orbit. All its predecessors fail to reach 1. Thus some $d>0$ works for all sufficiently large $X$, with at least $dX$ nonconverging integers below $X$. Fix $H$ with $2^{-H}<d/2$ and discard multiples of $2^H$. For each remaining bad integer $n=2^h u$, with $u$ odd and $0\le h<H$, the next shortcut from $u$ gives the bad unit $y=(3u+1)/2<2X$. Each $y$ accounts for at most $H$ of the original integers, since $u$ is determined by $y$.

Assign each such $y$ an exact-nine ancestor $a$ by the construction above. We have $a\le2^t y<2^{13123}X$. Each $a$ accounts for at most 13,122 distinct $y$ because fixing $t$ determines $y$ from $T^9(a)$. The Lean theorem `bad_seed_transport` verifies the size bound, the common future and reconstruction of the original $n$ from $(a,h,t)$. Consequently at least $dX/(2H\cdot13122)$ distinct nonconverging seeds in $511\bmod1024$ lie below $2^{13123}X$. Rescaling the cutoff gives **positive lower density even in this narrower class**. [Finite transport proof](../lean/CollatzMersenneReentry.lean)

This gives a decision criterion. If the fraction of eventually convergent seeds in $511\bmod1024$ approaches one even along a single sequence of increasing cutoffs (counting all positive seeds in the class up to each cutoff), Collatz follows. Proving that the corresponding *fast* fraction approaches one would suffice too. The positive fraction proved so far is compatible with a positive fraction of failures. A uniform bound forcing the failure fraction arbitrarily close to zero is the missing estimate.
