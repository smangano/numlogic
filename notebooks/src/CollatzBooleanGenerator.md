# The Boolean form of the Collatz map

This notebook builds, for every width k, a list of Boolean formulas that computes the shortcut Collatz map T on k-bit inputs, and then iterates those formulas instead of iterating numbers. It consolidates CollatzConsise, CollatzFinal, ProofOfCollatz, CollatzLogicGenerator, CollatzCycles, collatz3Proof, BoolProb and bcolatzScratch. All definitions live in the package CollatzBinary.wl, loaded by the first cell.

```wl setup
Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]
```

## The Collatz maps

collatz is the usual map and collatzT is the shortcut map that combines an odd step with the halving that always follows it.

```wl
{collatz[7], collatzT[7]}
```

```wl
collatzListT[7]
```

## Integers as lists of Boolean expressions

Boolean literals are the variables Subscript[x, k] and their negations, where Subscript[x, k] stands for bit k of the input and bit 0 is the units bit. A k-bit integer is the list of its bits written high bit first. A list of Boolean expressions in the input bits is therefore an integer-valued function of the input. False is binary 0 and True is binary 1. Formulas are kept in disjunctive normal form: an OR of clauses, each clause an AND of literals.

### Literal generators

The formulas follow patterns in the even and odd bit positions, so there are helpers for those.

```wl
xk[1]
```

```wl
xk[{1, 7, 9}]
```

```wl
nxk[0, 3]
```

```wl
{nxkEven[1, 7], xkOdd[1, 7]}
```

### Increment

The basic transformation on a formula is the increment, which turns every literal for bit i into the literal for bit i+1.

```wl
inc[(xk[0] && xk[1]) || (xk[0] && ! xk[2])]
```

A rule given as second argument overrides the increment for the literals it matches. Here bit 0 stays where it is.

```wl
inc[xk[0] && xk[1], xk[0] -> xk[0]]
```

A pattern given as third argument restricts the increment to the clauses that match it and discards the rest.

```wl
inc[(xk[0] && xk[1] && xk[3]) || (xk[0] && ! xk[2]), xk[0] -> xk[0], And[xk[0], xk[1], ___]]
```

### Append

append ANDs a literal into every clause, which keeps the result in disjunctive normal form. Clauses are sorted by bit index for readability.

```wl
append[(xk[0] && xk[1] && xk[3]) || (xk[0] && ! xk[2]), xk[4]]
```

## The generator

collatzTLogic[k] lists the k+1 output bits of T on a k-bit input. A k-bit input gives at most k+1 output bits because T(n) is less than 2n for n at least 2. There are two base cases, and for larger k the list consists of three new formulas h1[k], h2[k], h3[k] for the three highest output bits followed by the formulas of width k-1 with their two highest bits dropped.

```wl
collatzTLogic[1]
```

```wl
collatzTLogic[2]
```

The one-bit input 1 goes to 2, which is {1, 0}: the high output bit copies x0 and the low output bit is 0. For two bits, 2 goes to 1 and 3 goes to 5.

```wl
{collatzT[1], collatzT[2], collatzT[3]}
```

```wl
collatzTLogic[2] /. {xk[1] -> True, xk[0] -> True}
```

### The high bit h1

h1[k] is true exactly when T takes a k-bit input to k+1 bits. For k above 3 it is built from h1[k-2]: AND bit k-1 into every clause and add the clause x0 && x(k-2) && x(k-1).

```wl
Table[h1[k], {k, 1, 6}] // Column
```

CollatzLogicGenerator found the same formula in closed form, without recursion. The two agree as Boolean functions.

```wl
h1Direct[8]
```

```wl
Table[TautologyQ[Equivalent[h1[k], h1Direct[k]]], {k, 2, 20}] // Union
```

### The second bit h2

h2[k] treats even and odd k differently. For even k it is the increment of h2[k-1] with x0 held fixed, plus one new clause. For odd k the clauses of h2[k-1] that begin x0 && x2 each give two clauses, one with x1 injected and one with x2 injected, and the remaining clauses are only incremented.

```wl
Table[h2[k], {k, 2, 6}] // Column
```

### The third bit h3

h3[k] follows the same idea with two new clauses at every width.

```wl
Table[h3[k], {k, 2, 6}] // Column
```

## Checking the generator against arithmetic

Ten bits of input give eleven formulas, high bit first.

```wl
collatzTLogic[10] // Column
```

eval substitutes the bits of a number into the formulas and reads the result back as an integer.

```wl
{eval[collatzTLogic[12], 1111], collatzT[1111]}
```

```wl
eval[collatzTLogic[17], 99999] == collatzT[99999]
```

verifyCollatzTLogic[k] makes the comparison for every input below 2^k. The original MUnit notebooks made this check at 5, 7, 9 and 12 bits.

```wl
Table[k -> verifyCollatzTLogic[k], {k, 1, 12}]
```

The formulas stay small enough to use at widths far beyond any truth table. The table gives their total size at several widths.

```wl
Table[{k, LeafCount[collatzTLogic[k]]}, {k, {8, 16, 32, 64, 128}}] // Grid
```

```wl
With[{n = 2^100 + 12345678901234567891}, eval[collatzTLogic[101], n] == collatzT[n]]
```

## Iterating logic

Evaluating the formulas is useful for checking them, but the point is to iterate logically instead of numerically. functionForm turns the formulas into a function of Boolean arguments.

```wl
collatzTFunc[3]
```

collatzTMetaFunc takes a list of Boolean expressions of any length, applies the formulas of the matching width, converts back to disjunctive normal form and removes leading bits that have become identically False. Its output can be fed back in.

```wl
collatzTMetaFunc[xk[2, 0, -1]]
```

```wl
collatzTMetaFunc[collatzTMetaFunc[xk[2, 0, -1]]]
```

That is the logical form of T(T(n)) for every three-bit n at once.

```wl
{eval[collatzTMetaFunc[collatzTMetaFunc[xk[2, 0, -1]]], 7], collatzT[collatzT[7]]}
```

Iterating further shows the dynamics in the logical domain. The last rows alternate, mirroring the numerical cycle 1, 2, 1, 2.

```wl
NestList[collatzTMetaFunc, xk[2, 0, -1], 12] // Column
```

```wl
NestList[collatzT, 7, 12]
```

## Growth is decided by h1 and h2

h1[k] says the output has k+1 bits. For an input whose top bit is set, h2[k] says the output still has k bits, and when both are false the output has fewer bits. The two conditions are never true together.

```wl
Table[BooleanConvert[h1[k] && h2[k]], {k, {1, 2, 8, 99}}]
```

```wl
Table[SatisfiableQ[h1[k] && h2[k]], {k, 1, 60}] // Union
```

A proof for every k goes as follows. Every clause of h1[k] contains x(k-1). Without its extra even-width clause, every clause of h2[k] contains the negation of x(k-1), so those clauses conflict with all of h1[k]. The extra clause for even k contains x(k-1) together with the negations of x1 and of every even bit from 2 to k-2. The clause x0 && x(k-2) && x(k-1) of h1[k] conflicts with it at bit k-2, and every other clause of h1[k] descends from h1[2] and so contains x1.

For example h1[5] is satisfied by 21 and 25 and not by 17.

```wl
{h1[5], collatzT[{21, 25, 17}]}
```

satisfy lists the inputs below 2^k that make a formula true.

```wl
satisfy[h1, 8]
```

```wl
satisfy[h2, 8]
```

### How often each case occurs

For uniformly random input bits the probability of a formula is its number of satisfying inputs divided by 2^k. BoolProb computed this by inclusion and exclusion over the clauses; boolProb counts satisfying assignments directly and gives the same numbers.

```wl
Table[{k, boolProb[h1[k], xk[k - 1, 0, -1]], boolProbInclusionExclusion[h1[k]]}, {k, 3, 10}] // Grid
```

The counts for h1 are the Jacobsthal-type numbers Ceiling[2^(k-1)/3] studied in CollatzJacobsthalNumbers: 43 of the 128 eight-bit numbers with their top bit set move up a bucket.

```wl
Table[SatisfiabilityCount[h1[k], xk[k - 1, 0, -1]] == Ceiling[2^(k - 1)/3], {k, 2, 40}] // Union
```

```wl
Table[2. boolProb[h1[k], xk[k - 1, 0, -1]], {k, 3, 32}]
```

Restricted to inputs whose top bit is set, h2 holds for Floor[2^(k-2)/3] of them.

```wl
Table[SatisfiabilityCount[h2[k] && xk[k - 1], xk[k - 1, 0, -1]] == Floor[2^(k - 2)/3], {k, 2, 30}] // Union
```

## Finite-width proofs by logical iteration

Starting from the fully symbolic k-bit input, iterate until the list of formulas has fewer than k entries. When that happens, every input below 2^k has been taken below 2^(k-1) by the same number of steps, and it is the formulas that show it, not a loop over the inputs.

```wl
collatzProof[10]
```

collatzProofTrace returns every iterate. For three bits this is the derivation that collatz3Proof carried out by hand, one substitution at a time. The widths of its iterates and the final formulas:

```wl
Length /@ collatzProofTrace[3]
```

```wl
Last[collatzProofTrace[3]]
```

The widths of the iterates show the symbolic input rising and falling.

```wl
ListLinePlot[Table[Length /@ collatzProofTrace[k], {k, 5, 9}], PlotLegends -> Range[5, 9], AxesLabel -> {"step", "bits"}]
```

This is not a practical way to verify Collatz, because the formulas grow quickly with k and stepping through the 2^k inputs would be faster. Its interest is that one symbolic computation covers a whole width.

### Cross terms

crossTerms ANDs the output bits in pairs, or in larger sets, and minimises. A result of False means the two output bits are never on together.

```wl
crossTerms[collatzTLogic[5]] // Column
```

```wl
crossTerms[collatzTLogic[6], 4] // Column
```

The same can be asked of a later iterate.

```wl
crossTerms[Nest[collatzTMetaFunc, xk[6, 0, -1], 3]] // Short[#, 12] &
```

## Cycles

A cycle of length m is a solution of T^m(n) = n. In the logical form that is a satisfiability problem: each bit of the m-th iterate must be equivalent to the corresponding input bit. cyclesT[m, k] returns the positive solutions with at most k+1 bits.

```wl
cyclesT[2, 10]
```

```wl
Table[m -> cyclesT[m, 10], {m, 1, 6}]
```

Only the known cycle appears: odd m gives nothing and even m gives 1 and 2.
