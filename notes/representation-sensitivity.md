# How much of an encoding changes when one bit flips?

For a binary encoding $E$ of fixed input and output widths, write

$$S(E)=\max_{x,i}d_H(E(x),E(x\oplus e_i)).$$

Here $d_H$ counts differing positions and $e_i$ flips bit $i$. This is the **maximum stretch** of a cube edge. It equals the Lipschitz constant in Hamming distance, since we can transform any input into another by flipping each differing bit once. It counts changed output bits. Locating or recomputing even one changed bit may be expensive.

## Closest prior art

* [Mazumdar, Chandar and Wornell, Definition 1 and Proposition 1](https://arxiv.org/pdf/1305.3224#page=3) define the same quantity as **update efficiency**. For a fixed linear encoder it is the largest weight of the image of a unit vector. Their channel and error-correction assumptions are separate.
* [Benjamini, Cohen and Shinkar, p. 4](https://arxiv.org/pdf/1310.2017#page=4) distinguish maximum from average stretch. [Henzinger, Otop and Samanta, Theorem 7](https://arxiv.org/pdf/1404.6452#page=7) give a polynomial-time check for a specified Lipschitz bound on synchronized transducers with suitable automatic distances, including the letter-by-letter Hamming setting.
* [Johnston and Scott, §1.2 and Theorem 1](https://arxiv.org/pdf/1812.09215#page=3) separate stretch from **locality**, the number of input bits needed for any one output. For an equal-width bijection that puts input parity in a designated output bit, if its inverse has constant stretch and constant locality, the forward stretch is at least of order $\log n$. Apply their theorem to the inverse. [Rao and Shinkar, Theorem 2](https://arxiv.org/pdf/1501.03016#page=4) attain this order. The hypotheses on both directions and the absence of redundant bits matter.

## What this adds to our earlier measurements

Consider uniform $N$-bit inputs, read low bit first. All the bijections below preserve the full $N$ bits of entropy.

| Encoding | Maximum stretch | Memory in a synchronous, one-pass translator |
|---|---:|---|
| Identity | 1 | No state bit needed |
| Running XOR | $N$ | One bit |
| Negation modulo $2^N$ | $N$ | One bit |
| XOR each position $2j$ with position $j$ for positive odd $j$, leaving other positions unchanged | At most 2 | Linear in $N$ |

Flipping the first bit changes every running XOR. Negation sends the one-bit neighbors 0 and 1 to 0 and $2^N-1$. It is also the [two-state translation between the two signs](recoding-cost.md) on binary streams. Preserving low-bit prefixes and preserving Hamming distances are different requirements.

The final example is an involution consistent across widths. At width $4m$, pause after the first $2m$ bits. Each odd index $j$ in $[m,2m)$ has a later destination $2j$. With an all-zero continuation, the future outputs must reveal those independent bits. A translator that cannot reread its output must retain at least $\lfloor m/2\rfloor$ bits. This shows why the update bound and our streaming memory bound are incomparable.

## What can still be hidden?

Take the standard [reversible embedding, Preskill, equation (5.27)](https://www.lorentz.leidenuniv.nl/quantumcomputers/literature/preskill_5_update.pdf#page=15),

$$E(x,b)=(x,b\oplus f(x)).$$

For any Boolean $f$, this is its own inverse and changes at most two output bits per input flip. Starting with $b=0$ exposes the answer immediately. This example is per width and does not require the map to be computable by a fixed streaming device. Even for the familiar case of parity, the last bit can depend on every input. A stretch limit alone cannot certify where the computation occurred.

### Asking for every intermediate answer is different

Start a hold/toggle machine at zero. Suppose a deterministic reader, starting fresh for each query, can return the state after any requested prefix of $n$ commands by inspecting at most $q$ individual bits of the initial encoding. It can choose addresses adaptively. For $s=S(E)$,

$$n\le (2q+1)^s.$$

This is an application of the **greater-than** problem in [Mortensen, Pagh and Pătraşcu, Theorem 3](https://arxiv.org/pdf/cs/0502032#page=4). Their [§8](https://arxiv.org/pdf/cs/0502032#page=16) credits Fredman and omits the first tradeoff's proof. Here is a direct argument for the displayed bound.

1. Use inputs with just one toggle at zero-based index $i$. After $j$ commands the state is $[j>i]$. These $n$ encodings are distinct and within distance $s$ of the all-hold encoding.
2. For $k>1$ candidates in a radius-$r$ ball, choose a threshold splitting their indices as evenly as possible. Follow the reader's decision tree on the center. If the center is invalid, complete undefined branches arbitrarily to depth at most $q$. At least $\lfloor k/2\rfloor$ candidates must give the other answer. Each differs at some position read along this path.
3. Some position disagrees for at least $\lfloor k/2\rfloor/q$ candidates. Retain them and flip the center at that position. This shrinks their radius by one. A radius-zero ball contains at most one candidate, so the maximum count satisfies $k_r\le 2q k_{r-1}+1\le(2q+1)^r$.

This holds even with redundant storage. It limits random access to recorded answers. A device can instead read commands in order, keep one running bit, and answer as it goes. A Collatz step can act on the entire integer, and the [first-return test](../PRIOR_ART.md#autonomous-hold-and-toggle) allows arbitrary intermediate computation.

## Collatz checks

* The first eight shortcut parities for 1 and 3, in time order, are 10101010 and 11000101. The seeds differ in one input bit. The parities agree only at times 0 and 3 because the orbits then occupy opposite phases of the trivial cycle. This gives stretch at least $N-2$ for the first $N\ge4$ parities, continuing through the cycle.
* For a single shortcut step $T_N$ from $N$ to $N+1$ bits, sum the [Jacobsthal change probabilities](circuit-statistics.md#what-does-flipping-the-units-bit-do) over the low $N$ outputs. The mean number of these bits changed by flipping the units bit is $N/3-(2/9)(1-(-1/2)^N)$. The maximum is at least this large. A constant-state scan can therefore have linear stretch.
* For bijective recodings $R_N$, write $G_N=R_{N+1}T_NR_N^{-1}$. If forward and inverse stretches are at most $L$ uniformly, then $S(T_N)\le L^2 S(G_N)$ by composition. Such recodings preserve the single step's linear order of stretch. This is a direct consequence of the earlier calculation. It provides no orbit-length or convergence estimate.

**Scope.** The hold/toggle proof uses a numerical relation $x=2^c y+O(1)$ on deletion of a command, and its conditional part uses independently placed inputs. Hamming stretch implies neither. One changed bit can change the numerical value by $2^{N-1}$. Keep this measure for checking representations and reader costs. No general Collatz obstruction or priority claim follows from this review.
