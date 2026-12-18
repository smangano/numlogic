# Literal counts and bit flips for the two shortcut rules

Run `wolframscript -file experiments/CollatzCircuitStatistics.wls` from the root.
[The experiment](../experiments/CollatzCircuitStatistics.wls) uses the uniform distribution over
all $2^N$ words, including leading zeros. Zero maps to zero. Even inputs halve,
odd inputs go to $(3x\pm1)/2$. Iteration continues through cycles and retains
all output bits.

## How often do literals appear?

Each of the $N+1$ one-step output bits was minimized separately with
`BooleanMinimize[..., "DNF"]` and checked against its entire truth table.
The counts below are occurrences of $x_i$ and $\neg x_i$ summed over all inputs
and outputs of the circuit, counting each written occurrence once. They depend
on the choice of equivalent expression. These results used Wolfram 15.0.1.

| Width | Plus, positive | Plus, negated | Minus, positive | Minus, negated |
|---:|---:|---:|---:|---:|
| 3 | 9 | 4 | 10 | 4 |
| 4 | 21 | 10 | 23 | 12 |
| 5 | 36 | 20 | 41 | 24 |
| 6 | 60 | 36 | 66 | 41 |
| 7 | 88 | 55 | 99 | 65 |
| 8 | 127 | 81 | 138 | 93 |

At eight bits, $x_0,\neg x_0,x_1,\neg x_1$ occur $(26,6,8,7)$ times
for plus and $(29,6,13,12)$ for minus. The divisions into positive
and negative literals are quite similar in aggregate despite the different totals.

## What does flipping the units bit do?

The following probabilities are independent of how the formulas are written.
At eight bits the 128 pairs $(2u,2u+1)$ give these counts of differences at
each of the first eight output positions.

| Bit $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Plus | 0 | 64 | 32 | 48 | 40 | 44 | 42 | 43 |
| Minus | 128 | 0 | 64 | 32 | 48 | 40 | 44 | 42 |

For every $0\le j<N$, the exact proportions are

$$
 I^+_{0j}=\frac{2^j-(-1)^j}{3\cdot 2^j},
 \qquad
 I^-_{0j}=\frac{2^j+2(-1)^j}{3\cdot 2^j}.
$$

Indeed the two outputs in a pair are $u$ and $3u+c$, with $c=2$ for plus
and $c=1$ for minus. Write $u=2^j b+v$ with $0\le v<2^j$. The two bits
differ exactly when $\lfloor(3v+c)/2^j\rfloor$ is odd, since $3b$ and $b$
have the same parity. The only possible odd quotient is 1. The count of
$v$ with $2^j\le3v+c<2^{j+1}$ is
$\lceil(2^{j+1}-c)/3\rceil-\lceil(2^j-c)/3\rceil$.
Using $2^j\equiv(-1)^j\bmod 3$ gives the two formulas.

For plus the numerator after multiplying the probability by $2^j$ is
the [Jacobsthal number](https://mathworld.wolfram.com/JacobsthalNumber.html)
$J_j$. For $j\ge1$, $I^-_{0j}=I^+_{0,j-1}$. Both approach $1/3$.
Increasing the width leaves the existing probabilities unchanged and doubles
each raw count. The extra leading output bit $j=N$ is excluded from this identity.

## A random input bit over several ticks

The table gives the mean number of changed output bits after flipping one
uniformly chosen bit of one uniformly chosen input. Each cell gives plus / minus.
All widths 1 through 16 were enumerated. The table includes the high outputs.

| Width | 1 tick | 2 ticks | 4 ticks | 8 ticks |
|---:|---:|---:|---:|---:|
| 4 | 1.750 / 1.875 | 2.125 / 2.375 | 1.875 / 1.813 | 1.375 / 1.563 |
| 8 | 2.016 / 2.098 | 2.600 / 2.803 | 3.133 / 3.434 | 3.229 / 3.336 |
| 12 | 2.120 / 2.176 | 2.841 / 2.944 | 3.709 / 3.958 | 4.635 / 4.903 |
| 16 | 2.174 / 2.215 | 2.964 / 3.014 | 4.001 / 4.216 | 5.407 / 5.674 |

An additional exact check in the script concerns one step. Across all
$2^{N-1}$ unordered pairs for each flipped input bit, the excess total
number of changed output bits for minus over plus was $\lfloor2^N/3\rfloor$
for input bit 0. For input bit $i>0$ it was zero for odd $N$ and $(-1)^i$
for even $N$. This last comparison was checked for $1\le N\le16$.
The one-step difference is concentrated on the input that selects the branch.
These statistics by themselves give no criterion for convergence.
