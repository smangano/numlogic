# D2.10 · Can one rule keep distinguishing prefixes on 14031?

[Claude's review of D2.9](https://github.com/smangano/numlogic/commit/7524cfc5) proposes reading the **existing** witnesses before increasing the width. [D2.9](D29-routes.md) proved at least 84 low-first states for distinguishing the route into the first zero and 99 low-first states for a Positive clock. Neither number implies an infinite lower bound.

## A finite diagnostic and an infinite obligation

1. Replay only the saved D2.9 sets at widths 4–16. For each pair take the first positive common high word that forces different answers. Count distinct endings, reuse between widths and recurrence under binary shifts. Separate forced choices from arbitrary first choices. Include the individual paths and alternative endings in the offline Wolfram notebook.
2. A fixed list of $r$ tests can distinguish at most $2^r$ route prefixes or $3^r$ phase prefixes. Fill blanks arbitrarily. The signatures of incompatible rows still differ. Look for **a rule generating new endings**, rather than a finite list.
3. As a diagnostic for a single repeated low block, test the nested prefixes of zeros already covered by these inputs. Use every available high ending for a pair, allow a different ending for each pair, and leave inputs outside the two basins unspecified. A finite failure means only that the panel contains no witness for that pair.

Here is the proposed induction target. Write $F$ for the 14031 tick and $A$ for the **unshifted** scanner of 1494. From the [three scanner states](../../notes/1494-structure.md#1-the-tick-in-four-exact-forms), $F(4x)=1+2A(x)$, $F(2x+1)=A(x)$ and $A(2x)=2A(x)$. Hence $F^{2j}(4^j h)=A^{2j}(h)$. All intermediate values are positive when $h>0$. The [inverse scanner](../../lean/SmallMachineParents.lean) supplies a positive preimage of any positive target under $A$.

A sufficient condition is that **for each** $d\ge1$ we can construct some $y>0$ such that $y$ and $A^{6d}(y)$ hit zero through opposite entrances. For $i<j$ use $d=j-i$ and append $h=A^{-6i}(y)$ to the two prefixes of $6i$ and $6j$ zeros. Both start at widths congruent modulo three, so the same family separates clocks. This is a goal, not a claim that the exits differ. Infinite order of the unshifted scan only distinguishes integers.

**Stop** after the saved-panel analysis and short deductions. Do not extend the seed census, fit a growth exponent, or treat absence of an ending in this panel as an all-width obstruction. Ask Claude for a separate critique of the induction target and prior art before a substantial new search or proof effort.

[Myhill–Nerode, Malkin, Lemma 2.2](https://www.cs.columbia.edu/~tal/3261/fall24/Handouts/3_Myhill_Nerode.pdf#page=1) applies to every completion of the route labels. Our task is to force different labels with **two witnessed first hits**. The [older parity argument](../../PRIOR_ART.md#five-sources-on-1494-parity-encoding-and-certificate-costs) distinguishes full streams, which is insufficient here.
