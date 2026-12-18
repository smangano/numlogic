# Program length, parity, and the smallest surviving seed

The Kolmogorov complexity $K(s\mid b)$ is the length in bits of the shortest self-delimiting program that prints $s$ when given $b$. Runtime is unrestricted. Changing the universal programming language changes the bounds below by at most an additive constant. This measure allows arbitrary algorithms. The [integer-complexity defect](integer-complexity-and-orbits.md) counts ones in arithmetic expressions. [Grünwald and Vitányi on Kolmogorov complexity](https://homepages.cwi.nl/~paulv/papers/handbooklogic07.pdf)

## What a block of parity bits encodes

Let $P_b(x)$ give the parities of the first $b$ inputs to the shortcut map, starting at $x$. These words are in computable bijection with the residues modulo $2^b$. One direction runs Collatz. In the other direction even a brute-force scan of the residues finds the unique match. Thus

$$K(P_b(x)\mid b)=K(x\bmod 2^b\mid b)+O(1).$$

Across the interval $[2^b,2^{b+1})$ every word occurs once. In contrast, fixing one seed gives $K(P_b(x)\mid b)\le K(x)+O(1)$ at *every* horizon, since a program can store $x$ and simulate the requested number of steps. This includes any hypothetical divergent trajectory. Encoding the successive integers in reflected Gray code likewise changes the program length by at most a constant, since the encoding and its inverse are computable. [Terras's parity theorem, restated by Rozier](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=2) · [Lean parity-prefix proofs](../lean/CollatzDescent.lean) · [Leka's draft on fixed-seed parity compression](https://www.orges-leka.de/collatz_lossless_compression_kolmogorov_complexity.pdf#page=1)

## A sufficiently incompressible seed descends within its input width

Take $b\ge3$ and $2^b\le x<2^{b+1}$, so the leading one is followed by $b$ free bits. Suppose none of the first $b$ shortcut steps drops below $x$, and let $s$ be the number of odd steps. At an odd state $y\ge x\ge8$ the multiplier is $(3+1/y)/2\le(25/8)/2$. At an even state it is $1/2$. Multiplying along the orbit gives

$$1\le\frac{T^b(x)}x\le\frac{(25/8)^s}{2^b}.$$

Since $(25/8)^3<2^5$, this requires $s>3b/5$. Given $b$, the rank of $P_b(x)$ among the words with more than $3b/5$ ones identifies the whole seed in its dyadic interval. There are at most $2^{bH_2(3/5)}$ such words. Indeed, under independent bits with probability $3/5$ of one, each such word gets probability at least $(3/5)^{3b/5}(2/5)^{2b/5}$. Here $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$.

It follows that failure to descend by step $b$ implies

$$K(x\mid b)\le bH_2(3/5)+O(1),\qquad H_2(3/5)\approx0.970951.$$

This elementary estimate gives a first drop for sufficiently incompressible seeds. The coding constant depends on the chosen language. The bound neither tests the complexity of a particular seed effectively nor identifies the eventual cycle. Entropy counting has a long history in work on Collatz stopping times, and the cutoff here is chosen to keep the estimate elementary. [Lagarias on Terras and Everett](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/htmlo/node4-an.shtml) · [Rozier on entropy and least seeds](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=2)

## Typical pair words and the smallest seed

For the aligned recurrence $8w_{i+1}=9w_i+e_i$, each of the $2^k$ length-$k$ binary label words has a starting residue modulo $8^k$. At a physical seed $w\ge3$ the next label, if legal, is unique. For $0\le m\le k$, **at most $2^m$ of the $2^k$ words have a physical start below $8^m$**. Their first $m$ labels determine the starting residue modulo $8^m$ and therefore the entire seed in this range. Once that seed is known it can give only one continuation. [Lean normal form for finite windows](../lean/CollatzPairWindows.lean)

For example, at most one word in 1,024 at depth 60 can have a start below $8^{50}=2^{150}$. Yet the smallest physical seed found at this depth has just 120 bits. Both assertions concern the scaled state $w$. The fraction counts label words with equal weight. [Exact minimum-seed table](../claude/studio/seeds/minimal-seeds.csv)

In fact the least seed $m_k$ surviving $k\ge1$ pairs always satisfies $K(m_k\mid k)=O(1)$. The program scans physical seeds in increasing order and returns the first that survives $k$ pairs. The scan terminates because $8^k$ survives $k$ zero labels. Its label word likewise has bounded complexity given $k$. This pinpoints the limitation of the incompressibility method for this problem. Proving $m_k$ grows without bound would settle aligned-pair termination. Its shortest description given $k$ stays bounded regardless of whether that numerical growth holds.
