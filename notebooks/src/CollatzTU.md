# Shortcut Collatz T and its one-transition neighbor U

How much difference can one carry make? Both machines send 7 to 11. Give them 9 and T returns 14 while U returns 22. Here U means the alternative five-state machine from this project. The trace below shows exactly where the two computations part company.

This notebook is self-contained. Use Evaluation → Evaluate Notebook, or evaluate the initialization cells and then try collatzTLogic[4] and collatzULogic[4]. The argument is the input width. Use k as a variable because Mathematica reserves N for numerical approximation.

## Two Boolean machines, one changed transition

Both machines shift right on an even input. On an odd input T computes (3n + 1)/2. To see how U differs, drop the low 1 and read the remaining bits from right to left, starting with carry q = 2. Read two extra zeros above the word to finish the output.

For each bit b, emit the low bit of q + b, then update q. A zero lowers the carry by one down to a minimum of zero. A one sets the carry to 2, with a single exception. When the old carry is zero, T sets it to 1. U still sets it to 2.

```wl
Grid[{
  {"old q", "read b", "emit", "next q in T", "next q in U"},
  {0, 0, 0, 0, 0}, {0, 1, 1, 1, 2},
  {1, 0, 1, 0, 0}, {1, 1, 0, 2, 2},
  {2, 0, 0, 1, 1}, {2, 1, 1, 2, 2}},
 Frame -> All, Background -> {None, {LightGray, None, LightYellow}}]
```

The following circuit represents the carry by two Boolean flags. The flag pos means q ≥ 1 and two means q = 2. Exactly when pos is true and two is false, q is 1 and the output bit flips. The low input bit gates that flip so even inputs just shift. The two new flags are computed together from the old flags.

```wl init
(
ClearAll[`tuLogic, `collatzTLogic, `collatzULogic, `x];
tuLogic[k_Integer?Positive, reset_] := Module[
  {odd = Subscript[x, 0], pos = True, two = True, b, out},
  Reverse@Table[
    b = If[i + 1 < k, Subscript[x, i + 1], False];
    out = Xor[b, odd && pos && !two];
    {pos, two} = {b || two, b && (reset || pos)};
    out, {i, 0, k}]
  ];
collatzTLogic[0] = collatzULogic[0] = {};
collatzTLogic[k_Integer?Positive] := tuLogic[k, False];
collatzULogic[k_Integer?Positive] := tuLogic[k, True];
)
```

For k positive, the result is a list of k + 1 Boolean expressions in the same order as written binary digits, highest first. Subscript[x, 0] is the units bit. The extra output bit preserves growth. The empty list at width zero follows the convention of CollatzBinary.wl.

```wl
collatzTLogic[4]
```

```wl
collatzULogic[4]
```

## The first disagreement

Substitute the bits of an integer for the Boolean inputs and read the result as a binary number. This evaluator rejects inputs that would be truncated.

```wl init
(
ClearAll[tuEval];
tuEval[logic_List, n_Integer?NonNegative] := If[
  Length[logic] < 2 || n >= 2^(Length[logic] - 1),
  Missing["InputDoesNotFit"],
  FromDigits[Boole[logic /. Subscript[x, i_Integer] :> (BitGet[n, i] == 1)], 2]
  ];
)
```

```wl
{tuEval[collatzTLogic[4], 9], tuEval[collatzULogic[4], 9]}
```

Here are all the disagreements among the sixteen four-bit inputs, including words with leading zeros.

```wl
With[{t = collatzTLogic[4], u = collatzULogic[4]},
  Select[Table[{n, tuEval[t, n], tuEval[u, n]}, {n, 0, 15}],
    #[[2]] != #[[3]] &]]
```

### Read 1001 from the right

The low 1 selects the odd branch. The next two zeros take the carry from 2 to 1 to 0. Both machines now read a 1 and emit a 1. Look at the outgoing carries on this row. They differ, so the two padding zeros produce different high bits. Read the emitted columns from bottom to top to recover T = 01110 and U = 10110.

```wl init
(
ClearAll[tuTrace, tuCompare];
tuTrace[k_Integer?Positive, n_Integer?OddQ] := Module[
  {qt = 2, qu = 2, b, beforeT, beforeU, rows},
  rows = Table[
    b = BitGet[n, i];
    {beforeT, beforeU} = {qt, qu};
    qt = Quotient[3 b + beforeT, 2];
    qu = If[b == 1, 2, Max[0, beforeU - 1]];
    {If[i < k, i, "pad"], b, beforeT, beforeU,
      Mod[beforeT + b, 2], Mod[beforeU + b, 2], qt, qu},
    {i, 1, k + 1}];
  Grid[Prepend[rows, {"bit i", "read", "T in", "U in",
      "T emits", "U emits", "T out", "U out"}],
    Frame -> All, Background -> {None, Prepend[
      (Which[#[[3]] != #[[4]], LightBlue, #[[7]] != #[[8]], LightYellow,
          True, None] & /@ rows), LightGray]}]
  ];
tuCompare[k_Integer?Positive, n_Integer?NonNegative] /; n < 2^k :=
  With[{t = tuEval[collatzTLogic[k], n], u = tuEval[collatzULogic[k], n]},
    Column[{
      Grid[{{"word", "binary", "decimal"},
        {"input", IntegerString[n, 2, k], n},
        {"T", IntegerString[t, 2, k + 1], t},
        {"U", IntegerString[u, 2, k + 1], u}},
        Frame -> All, Background -> {None, {LightGray}}],
      If[EvenQ[n], "Even input. Both machines shift right.", tuTrace[k, n]]
      }, Spacings -> 1]];
)
```

```wl
tuCompare[4, 9]
```

Yellow marks a change from equal to unequal carries. Blue marks different incoming carries. Try 7, 9 and 17, then add leading zeros. Padding changes the printed width while preserving both values.

```wl noeval
Manipulate[
  tuCompare[Max[4, IntegerLength[n, 2]] + extra, n],
  {{n, 9, "input"}, 0, 127, 1, Appearance -> "Labeled"},
  {{extra, 0, "leading zeros to add"}, 0, 4, 1, Appearance -> "Labeled"},
  TrackedSymbols :> {n, extra}]
```

## Why U has a short Boolean formula

On the odd branch a 1 erases all earlier carry history in U. Carry 1 occurs exactly when the previous two bits in reading order were 1 then 0, counting the low 1 that selected the branch. For output position i, the incoming carry is therefore 1 exactly when bit i − 1 is set and bit i is clear. At i = 0 the output simply copies bit 1.

Once the odd branch is selected, each U output needs only three neighboring bits. The following independent construction uses False outside the word. The extra bit[0] in the AND also covers even inputs.

```wl init
(
ClearAll[localULogic];
localULogic[k_Integer?Positive] := Module[{bit},
  bit[j_] := If[0 <= j < k, Subscript[x, j], False];
  Table[Xor[bit[i + 1], bit[0] && bit[i - 1] && !bit[i]], {i, k, 0, -1}]
  ];
)
```

```wl
localULogic[5]
```

We can check the local formula symbolically, one output wire at a time. TautologyQ tests equivalence for every assignment of the input bits.

```wl
And @@ Table[
  And @@ MapThread[TautologyQ[Equivalent[#1, #2]] &,
    {collatzULogic[k], localULogic[k]}], {k, 1, 32}]
```

## From k bits to k + 1

In either machine, output i only reads up through input i + 1. When we add a new high input bit at position k, the old outputs 0 through k − 2 retain their formulas. Only the old top two positions can change, and a new output position appears. Drop the high positions to see the shared part for the four-to-five-bit extension.

```wl
Grid[Prepend[Table[With[{old = Drop[f[4], 2], new = Drop[f[5], 3]},
    {f, Column[old], old === new}], {f, {collatzTLogic, collatzULogic}}],
  {"generator", "outputs 2, 1, 0", "same at width 5?"}],
  Frame -> All, Background -> {None, {LightGray}}]
```

## Growth along an orbit

To take another step, build the next circuit at the width of the current value. Keeping only the original width would discard high bits. Starting at 31, even the first two steps agree. By the fifth step U has grown to ten bits from five.

```wl init
(
ClearAll[tuStep];
tuStep[f_, n_Integer?NonNegative] := tuEval[f[IntegerLength[n, 2]], n];
)
```

```wl
Grid[Prepend[Transpose[{Range[0, 5],
    NestList[tuStep[collatzTLogic, #] &, 31, 5],
    NestList[tuStep[collatzULogic, #] &, 31, 5]}],
  {"step", "T", "U"}], Frame -> All, Background -> {None, {LightGray}}]
```

For U, every positive seed of initial bit length k reaches 1 within k(k + 2) − 1 steps. The proof in lean/SmallMachineUConvergence.lean also bounds the width by 2k. Here we use that deadline to stop the example at the first visit to 1. These bounds apply to U. The analogous question of whether every positive seed reaches 1 for T remains open.

```wl
With[{k = IntegerLength[31, 2]},
  NestWhileList[tuStep[collatzULogic, #] &, 31, # != 1 &, 1, k (k + 2) - 1]]
```

## Check the circuits against arithmetic

For odd n, U shifts right and flips exactly the bits where a 1 sits just below a 0 in the original word. The mask below implements that rule on whole integers. The checks cover every input at each width through ten bits, including zero.

```wl
With[{t = Function[n, If[EvenQ[n], n/2, (3 n + 1)/2]],
      u = Function[n, If[EvenQ[n], n/2,
        BitXor[BitShiftRight[n, 1], BitAnd[BitShiftLeft[n, 1], BitNot[n]]]]]},
  And @@ Table[With[{a = collatzTLogic[k], b = collatzULogic[k]},
    AllTrue[Range[0, 2^k - 1], tuEval[a, #] == t[#] && tuEval[b, #] == u[#] &]],
    {k, 1, 10}]]
```

### Where to read more

In the numlogic repository, notes/five-state-convergence.md explains why U eventually returns. The carry table is defined in lean/SmallMachineFiveArithmetic.lean. The local rule follows from odd_low and odd_cell in lean/SmallMachineUCell.lean. CollatzBooleanGenerator.nb gives the original inductive construction for T, which can produce different-looking but equivalent Boolean expressions.
