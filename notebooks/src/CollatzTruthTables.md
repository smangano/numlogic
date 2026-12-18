# Finding the formulas: truth tables, patterns and finite-width arguments

Where the generator in CollatzBooleanGenerator came from. Minimise the truth table of T at each small width, compare consecutive widths clause by clause, and read off the rules that take width k-1 to width k. The last section follows individual bit patterns through the formulas to show that no small number escapes. This notebook consolidates the Boolean parts of Collatz, CollatzLogic, CollatzPatterns, CollatzProofs and CollatzData.

```wl setup
Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]
```

## From a truth table to formulas

truthTableLogic[f, k, m] tabulates an integer function f on all k-bit inputs and returns one Boolean formula for each of the m output bits, high bit first.

```wl
truthTableLogic[collatzT, 2, 3]
```

```wl
truthTableLogic[collatzT, 3, 4] // Column
```

```wl
truthTableLogic[collatzT, 5, 6] // Column
```

Any integer function can be treated this way. The first experiments tabulated the odd branch alone, 3n+1 on odd n and 0 on even n, which needs two more output bits than input bits.

```wl
truthTableLogic[If[OddQ[#], 3 # + 1, 0] &, 4, 6] // Column
```

truthTableLogic2 does the same for a function of two inputs, here three-bit addition in the variables x and y.

```wl
truthTableLogic2[Plus, 2, 3] // Column
```

## Transition rules

transitionRules[k] pairs each output bit with its formula. Output bit j is written as a rule for Subscript[x, j], so the rules can be substituted into a list of bits.

```wl
transitionRules[3]
```

```wl
Table[transitionRules[k], {k, 1, 6}] // Column
```

Substituting the rules into the bit list gives T, and substituting again gives T of T, as long as the values still fit in the width of the rules. This was the first way the formulas were iterated; collatzTMetaFunc in CollatzBooleanGenerator replaces it and picks the right width at every step.

```wl
NestList[BooleanMinimize /@ (# /. transitionRules[3]) &, xk[3, 0, -1], 3] // Column
```

## The low bits do not change with the width

Dropping the two highest formulas at width k leaves exactly the formulas at width k+1 with their three highest dropped. Only three formulas are new at each width.

```wl
sameFunctions[a_List, b_List] := Length[a] == Length[b] && And @@ MapThread[TautologyQ[Equivalent[#1, #2]] &, {a, b}]
```

```wl
Table[k -> sameFunctions[Drop[truthTableLogic[collatzT, k, k + 1], 2], Drop[truthTableLogic[collatzT, k + 1, k + 2], 3]], {k, 2, 10}]
```

## How the high formulas change from one width to the next

### The high bit

The clauses of the highest output bit, shown as lists of bit indices.

```wl
indexSets[expr_] := Sort[(index /@ (List @@ #) &) /@ clauses[expr]]
```

```wl
Table[k -> indexSets[First[truthTableLogic[collatzT, k, k + 1]]], {k, 2, 9}] // Column
```

Each width takes the clauses from two widths back, appends the new top bit, and adds one clause {0, k-2, k-1}. That is the recursion h1.

```wl
Table[k -> TautologyQ[Equivalent[First[truthTableLogic[collatzT, k, k + 1]], h1[k]]], {k, 1, 11}]
```

### The second bit

```wl
Table[k -> truthTableLogic[collatzT, k, k + 1][[2]], {k, 2, 8}] // Column
```

Going from an odd width to the next even width, every clause is incremented with x0 held fixed and one clause is new. For example, from width 5 to width 6:

```wl
{inc[truthTableLogic[collatzT, 5, 6][[2]], xk[0] -> xk[0]], truthTableLogic[collatzT, 6, 7][[2]]} // Column
```

Going from an even width to the next odd width, a clause that starts x0 && x2 becomes two clauses, one with x1 injected after the increment and one with x2 injected. From width 6 to width 7:

```wl
{inc[truthTableLogic[collatzT, 6, 7][[2]], xk[0] -> xk[0]], truthTableLogic[collatzT, 7, 8][[2]]} // Column
```

These observations are the recursion h2, and the corresponding ones for the third bit are h3.

```wl
Table[k -> {TautologyQ[Equivalent[truthTableLogic[collatzT, k, k + 1][[2]], h2[k]]], TautologyQ[Equivalent[truthTableLogic[collatzT, k, k + 1][[3]], h3[k]]]}, {k, 2, 11}]
```

CollatzPatterns compared the clause sets themselves, not only the Boolean functions. The generator and the minimised truth table have the same clauses at these widths wherever the entry below is True.

```wl
clauseSet[expr_] := Sort[(Sort[List @@ #] &) /@ clauses[expr]]
```

```wl
Table[k -> Table[clauseSet[truthTableLogic[collatzT, k, k + 1][[j]]] === clauseSet[{h1, h2, h3}[[j]][k]], {j, 3}], {k, 4, 11}]
```

All bits together:

```wl
Table[k -> sameFunctions[truthTableLogic[collatzT, k, k + 1], collatzTLogic[k]], {k, 1, 11}]
```

## Which inputs lose a bit

At width 4 the output has only three significant bits when the two highest formulas are both false.

```wl
BooleanMinimize[! h1[4] && ! h2[4] && xk[3]]
```

```wl
Select[Range[8, 15], BitLength[collatzT[#]] == 3 &]
```

## Following bit patterns through the formulas

The following arguments use the transition formulas instead of arithmetic to show that no number of a given width escapes. transition applies the formulas of the right width to a list of bits, some of which may still be symbolic.

```wl
transition[bits_List] := BooleanMinimize /@ substituteBits[truthTableLogic[collatzT, Length[bits], Length[bits] + 1], bits]
```

### Two bits

A two-bit number has the form {True, x0}. To escape it must first become a three-bit number, and the high formula at width 2 is x0 && x1, so the only candidate is 3.

```wl
transition[{True, xk[0]}]
```

```wl
transition[{True, True}]
```

So 3 goes to {1, 0, 1}, which is 5. Whether 3 escapes is now the question of whether 5 escapes.

```wl
transition[{True, False, True}]
```

This is {1, 0, 0, 0}, which is 8, and a power of two halves down to 1. From here on an argument stops when the pattern reaches a narrower width that is already settled or reaches a power of two.

### Three bits

A three-bit number is {True, x1, x0}.

```wl
transition[{True, xk[1], xk[0]}]
```

The high bit is x0, so only odd inputs grow, and then the two low output bits are equal: both 0 or both 1. With x1 False the result is 8. With x1 True it is {1, 0, 1, 1}, which is 11.

```wl
transition[{True, xk[1], True}]
```

```wl
NestList[DeleteCases[transition[#], False, {1}, 1] /. {False, r___} :> {r} &, {True, True, True}, 10] /. {True -> 1, False -> 0} // Column
```

The pattern for 7 rises to five bits at 17 and 26, then falls through 13, 20, 10 and 5 to 8.

```wl
collatzListT[7]
```

### Four bits

A four-bit number is {True, x2, x1, x0}.

```wl
transition[{True, xk[2], xk[1], xk[0]}]
```

It grows to five bits only if x0 is True and x1 or x2 is True. That leaves three cases.

```wl
transition[{True, False, True, True}]
```

```wl
transition[{True, True, False, True}]
```

```wl
transition[{True, True, True, True}]
```

The first is 17, already seen to collapse in the three-bit argument. The second is {1, 0, 1, 0, 0}, which is 20 and loses two bits at once. The third is 23, and its path reaches 80, which ends in four zeros.

```wl
collatzListT[23]
```

The original notebook began the five-bit argument in the same way and stopped at the pattern for 47, whose path is long. Past this width the case analysis is better left to collatzProof in CollatzBooleanGenerator, which carries all the cases at once.

```wl
Length[collatzListT[47]]
```
