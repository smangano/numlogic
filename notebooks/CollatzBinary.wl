(* ::Package:: *)

(* CollatzBinary.wl - the shared code of the numlogic Mathematica notebooks.

   Load it from a notebook in this directory with

       Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]

   or from the repository root with  Get["notebooks/CollatzBinary.wl"].

   The package collects the definitions that were repeated across the original
   notebooks (see notebooks/README.md for the old-name to new-name table):

     1. the Collatz maps, trajectories and bit pictures;
     2. bit-width buckets and their transition cases (the Jacobsthal counts);
     3. Boolean literals Subscript[x, k] and the tools that build formulas;
     4. the inductive generator collatzTLogic[k] for the Boolean form of T;
     5. evaluation, logical iteration, finite-width proofs and cycles;
     6. truth-table minimisation, used to discover and to check the generator;
     7. adder circuits and the other Boolean machines;
     8. probabilities of Boolean expressions under uniform input bits.

   Conventions.  T is the shortcut map: n/2 for even n and (3n+1)/2 for odd n.
   Subscript[x, k] is bit k of the input and bit 0 is the units bit.  A list of
   Boolean expressions is an integer written high bit first, so {x2, x1, x0} is
   a three-bit input and collatzTLogic[3] is a list of four output bits. *)

BeginPackage["CollatzBinary`"];

(* 1. numbers *)
collatz::usage = "collatz[n] is n/2 for even n and 3n+1 for odd n.";
collatzT::usage = "collatzT[n] is the shortcut map: n/2 for even n and (3n+1)/2 for odd n.";
collatzList::usage = "collatzList[n] lists the collatz trajectory of n down to its first value at or below 1.";
collatzListT::usage = "collatzListT[n] lists the collatzT trajectory of n down to its first value at or below 1.";
lowBits::usage = "lowBits[n, b] is the integer formed by the b low bits of n.";
highBits::usage = "highBits[n, b] is the integer formed by the b leading bits of n.";
collatzPlot::usage = "collatzPlot[n, width] draws the binary digits of the collatz trajectory of n, one row per step, padded to width.";
collatzPlotT::usage = "collatzPlotT[n, width] is collatzPlot for the shortcut map.";
stoppingTime::usage = "stoppingTime[n] is the number of collatzT steps until the trajectory of n first falls below n. It is Infinity for n = 1.";
excursion::usage = "excursion[n] is the largest value on the collatzT trajectory of n divided by n.";
zeroDigits::usage = "zeroDigits[n] counts the zero digits in the binary form of n.";

(* 2. buckets *)
bucket::usage = "bucket[n] lists the integers with exactly n binary digits, 2^(n-1) through 2^n - 1.";
bucketIndex::usage = "bucketIndex[k] is the number of binary digits of k, so k lies in bucket[bucketIndex[k]].";
bucketCase::usage = "bucketCase[x] is 1 when collatzT moves x down one bucket, 2 when it stays, and 3 when it moves up one bucket.";
bucketCaseCount::usage = "bucketCaseCount[n, c] counts the members of bucket[n] with bucketCase c by direct enumeration.";
bucketCaseFormula::usage = "bucketCaseFormula[n, c] is the closed form for bucketCaseCount[n, c]: 2^(n-2) (0 at n = 1), Floor[2^(n-2)/3] and Ceiling[2^(n-1)/3] for c = 1, 2, 3.";
bucketCases::usage = "bucketCases[n] lists the bucketCase of each step of the collatzT trajectory of n.";
bucketCasesToReturn::usage = "bucketCasesToReturn[n] lists the bucketCase of each step until the trajectory first falls below n.";
bucketTransitions::usage = "bucketTransitions[n, c1, c2] lists the images collatzT[x] of the members x of bucket[n] with bucketCase c1 whose image has bucketCase c2.";
bucketGraph::usage = "bucketGraph[n] draws the buckets visited by the collatzT trajectory of n, with edges numbered by step.";
jacobsthal::usage = "jacobsthal[n] is the Jacobsthal number J(n) = (2^n - (-1)^n)/3.";

(* 3. literals and formula tools *)
x::usage = "Subscript[x, k] is the Boolean variable for bit k of the input.";
xk::usage = "xk[k] is Subscript[x, k]. xk[list] maps over a list. xk[i, j] and xk[i, j, step] give the literals for Range[i, j, step].";
nxk::usage = "nxk[...] gives the negations of xk[...].";
xkEven::usage = "xkEven[i, j] lists the literals with even index from i through j.";
xkOdd::usage = "xkOdd[i, j] lists the literals with odd index from i through j.";
nxkEven::usage = "nxkEven[i, j] lists the negated literals with even index from i through j.";
nxkOdd::usage = "nxkOdd[i, j] lists the negated literals with odd index from i through j.";
index::usage = "index[literal] is the bit index of Subscript[x, k] or its negation.";
inc::usage = "inc[expr] raises every bit index in expr by one. inc[expr, rule] applies rule first to the literals it matches. inc[expr, rule, pattern] keeps only the clauses of expr that match pattern, increments them and ORs the results.";
append::usage = "append[expr, lit] ANDs the literal into every clause of a DNF expression and sorts each clause by bit index.";
clauses::usage = "clauses[expr] lists the clauses of a DNF expression.";
toSymbols::usage = "toSymbols[expr] replaces Subscript[x, k] by the symbol xk (x0, x1, ...) in the current context.";
fromSymbols::usage = "fromSymbols[expr] replaces symbols named x0, x1, ... by Subscript[x, 0], Subscript[x, 1], ...";
clauseToInteger::usage = "clauseToInteger[clause] is the integer whose one bits are the positive literals of the clause.";

(* 4. the generator *)
h1::usage = "h1[k] is the Boolean formula for output bit k (the new high bit) of collatzT on a k-bit input.";
h2::usage = "h2[k] is the Boolean formula for output bit k-1 of collatzT on a k-bit input.";
h3::usage = "h3[k] is the Boolean formula for output bit k-2 of collatzT on a k-bit input.";
h1Direct::usage = "h1Direct[k] is the closed, non-recursive form of h1[k] for k >= 2.";
collatzTLogic::usage = "collatzTLogic[k] lists the k+1 Boolean formulas, high bit first, for collatzT on the k-bit input {x(k-1), ..., x0}.";

(* 5. evaluation, iteration, proofs *)
eval::usage = "eval[expr, n] substitutes the bits of n for the variables Subscript[x, k]. A list of formulas gives the integer it spells, high bit first; a single formula gives True or False.";
verifyCollatzTLogic::usage = "verifyCollatzTLogic[k] tests eval[collatzTLogic[k], n] == collatzT[n] for every n below 2^k.";
functionForm::usage = "functionForm[expr, k] turns formulas in Subscript[x, 0..k-1] into a Function of the k arguments x(k-1), ..., x0.";
collatzTFunc::usage = "collatzTFunc[k] is functionForm[collatzTLogic[k], k].";
substituteBits::usage = "substituteBits[logic, inputs] replaces Subscript[x, k] in logic by the entries of inputs, which are written high bit first.";
collatzTMetaFunc::usage = "collatzTMetaFunc[list] applies the Boolean form of collatzT to a list of Boolean expressions, converts to DNF and drops leading False bits. Iterate it with Nest.";
collatzProofTrace::usage = "collatzProofTrace[k] iterates collatzTMetaFunc from the symbolic k-bit input until the result has fewer than k bits, and returns every iterate. collatzProofTrace[k, max] stops after max steps.";
collatzProof::usage = "collatzProof[k] is True when the symbolic k-bit input shrinks below k bits within 10k logical steps. collatzProof[k, max] allows max steps.";
satisfy::usage = "satisfy[gen, k] lists the integers below 2^k that satisfy the formula gen[k].";
cyclesT::usage = "cyclesT[m, k] lists the positive integers below 2^(k+1) fixed by m steps of collatzT, found from the Boolean form. cyclesT[m, k, max] returns up to max solutions.";
crossTerms::usage = "crossTerms[logic] gives {i, j} -> minimised (bit i AND bit j) for every pair of output bits. crossTerms[logic, m] does the same for every set of m bits.";

(* 6. truth tables *)
truthTableLogic::usage = "truthTableLogic[f, nBits, oBits] gives the oBits Boolean formulas, high bit first, of the integer function f on nBits-bit inputs, read off its truth table.";
truthTableLogic2::usage = "truthTableLogic2[f, nBits, oBits] is the same for a function f[a, b] of two nBits-bit inputs, in variables Subscript[x, k] and Subscript[y, k].";
y::usage = "Subscript[y, k] is the Boolean variable for bit k of a second input.";
transitionRules::usage = "transitionRules[k] gives the rules Subscript[x, j] -> formula for the k+1 output bits of collatzT on k-bit inputs, derived from the truth table.";

(* 7. machines *)
fullAdd::usage = "fullAdd[a, b, carry] gives {carry out, sum} for one full adder.";
fullAddVec::usage = "fullAddVec[a, b] adds two lists of Boolean expressions written high bit first. The result has one more entry than the longer input.";
shiftRight::usage = "shiftRight[list] drops the low bit.";
shiftLeft::usage = "shiftLeft[list] appends a False low bit.";
normOr::usage = "normOr[a, b] ORs two bit lists after padding the shorter with False on the left.";
addOne::usage = "addOne[list] is the add-one machine fullAddVec[list, {True}].";
leftOddRightEven::usage = "leftOddRightEven[list] shifts left when the low bit is True and right when it is False. Leading False wires are dropped.";
collatzAdderLogic::usage = "collatzAdderLogic[list] computes collatzT on a bit list with three additions and a shift, selected by the low bit. On xk[k-1, 0, -1] it is equivalent to collatzTLogic[k].";
copyFlip::usage = "copyFlip[list] is the copy-flip machine (table 1494 of notes/small-machines.md). An n-wire input gives n+1 output wires.";

(* 8. probabilities *)
boolProb::usage = "boolProb[expr] is the probability that expr is True when its variables are independent fair bits. boolProb[expr, vars] uses the given variable list.";
boolProbInclusionExclusion::usage = "boolProbInclusionExclusion[expr] computes the same probability by inclusion and exclusion over the clauses, as the original BoolProb notebook did.";

Begin["`Private`"];

(* ------------------------------------------------------------------ *)
(* 1. numbers                                                          *)
(* ------------------------------------------------------------------ *)

SetAttributes[{collatz, collatzT, lowBits, highBits, zeroDigits}, Listable];

collatz[n_Integer] := If[EvenQ[n], Quotient[n, 2], 3 n + 1]
collatzT[n_Integer] := If[EvenQ[n], Quotient[n, 2], Quotient[3 n + 1, 2]]

collatzList[n_Integer?Positive] := NestWhileList[collatz, n, # > 1 &]
collatzListT[n_Integer?Positive] := NestWhileList[collatzT, n, # > 1 &]

lowBits[n_Integer?NonNegative, b_Integer?NonNegative] := Mod[n, 2^b]
highBits[n_Integer?NonNegative, b_Integer?NonNegative] := Quotient[n, 2^Max[0, BitLength[n] - b]]

collatzPlot[n_Integer?Positive, width_Integer?Positive] :=
  ArrayPlot[IntegerDigits[#, 2, width] & /@ collatzList[n]]
collatzPlotT[n_Integer?Positive, width_Integer?Positive] :=
  ArrayPlot[IntegerDigits[#, 2, width] & /@ collatzListT[n]]

stoppingTime[1] = Infinity;
stoppingTime[n_Integer /; n > 1] := Module[{m = n, t = 0}, While[m >= n, m = collatzT[m]; t++]; t]

excursion[n_Integer?Positive] := Max[collatzListT[n]]/n

zeroDigits[n_Integer?NonNegative] := Count[IntegerDigits[n, 2], 0]

(* ------------------------------------------------------------------ *)
(* 2. buckets                                                          *)
(* ------------------------------------------------------------------ *)

SetAttributes[{bucketIndex, bucketCase}, Listable];

bucket[n_Integer?Positive] := Range[2^(n - 1), 2^n - 1]
bucketIndex[k_Integer?Positive] := BitLength[k]

bucketCase[k_Integer?Positive] := 2 + Sign[BitLength[collatzT[k]] - BitLength[k]]

bucketCaseCount[n_Integer?Positive, c : 1 | 2 | 3] := Count[bucketCase[bucket[n]], c]

bucketCaseFormula[1, 1] = 0;
bucketCaseFormula[n_Integer?Positive, 1] := 2^(n - 2)
bucketCaseFormula[n_Integer?Positive, 2] := Floor[2^(n - 2)/3]
bucketCaseFormula[n_Integer?Positive, 3] := Ceiling[2^(n - 1)/3]

bucketCases[n_Integer?Positive] := bucketCase[Most[collatzListT[n]]]
bucketCasesToReturn[n_Integer /; n > 1] :=
  bucketCase[Most[NestWhileList[collatzT, n, # >= n &]]]

bucketTransitions[n_Integer?Positive, c1 : 1 | 2 | 3, c2 : 1 | 2 | 3] :=
  Select[collatzT[Select[bucket[n], bucketCase[#] == c1 &]], bucketCase[#] == c2 &]

bucketGraph[n_Integer?Positive] := Graph[
  MapIndexed[DirectedEdge[#1[[1]], #1[[2]], #2[[1]]] &, Partition[bucketIndex[collatzListT[n]], 2, 1]],
  VertexLabels -> Placed[Automatic, Center], VertexLabelStyle -> Blue, EdgeLabels -> "EdgeTag"]

jacobsthal[n_Integer?NonNegative] := (2^n - (-1)^n)/3

(* ------------------------------------------------------------------ *)
(* 3. literals and formula tools                                       *)
(* ------------------------------------------------------------------ *)

xk[k_Integer] := Subscript[x, k]
xk[l_List] := xk /@ l
xk[i_Integer, j_Integer] := xk[Range[i, j]]
xk[i_Integer, j_Integer, di_Integer] := xk[Range[i, j, di]]

nxk[k_Integer] := ! xk[k]
nxk[l_List] := Not /@ xk[l]
nxk[i_Integer, j_Integer] := Not /@ xk[i, j]
nxk[i_Integer, j_Integer, di_Integer] := Not /@ xk[i, j, di]

xkEven[i_Integer, j_Integer] := xk[i + Mod[i, 2], j, 2]
xkOdd[i_Integer, j_Integer] := xk[i + Mod[i + 1, 2], j, 2]
nxkEven[i_Integer, j_Integer] := nxk[i + Mod[i, 2], j, 2]
nxkOdd[i_Integer, j_Integer] := nxk[i + Mod[i + 1, 2], j, 2]

index[Subscript[_, i_Integer]] := i
index[! Subscript[_, i_Integer]] := i

clauses[expr_Or] := List @@ expr
clauses[False] = {};
clauses[expr_] := {expr}

inc[expr_] := expr /. Subscript[v_Symbol, i_Integer] :> Subscript[v, i + 1]
inc[expr_, rule_] := expr /. {rule, Subscript[v_Symbol, i_Integer] :> Subscript[v, i + 1]}
inc[expr_, rule_, pattern_] := Or @@ inc[Cases[clauses[expr], pattern], rule]

append[False, _] = False;
append[expr_Or, lit_] := append[#, lit] & /@ expr
append[expr_And, lit_] := SortBy[Append[expr, lit], index]
append[expr_, lit_] := SortBy[expr && lit, index]

toSymbols[expr_] := expr /. Subscript[x, i_Integer] :> Symbol["x" <> IntegerString[i]]

fromSymbols[expr_] := expr /. s_Symbol /; StringMatchQ[SymbolName[Unevaluated[s]], "x" ~~ DigitCharacter ..] :>
   Subscript[x, FromDigits[StringDrop[SymbolName[Unevaluated[s]], 1]]]

clauseToInteger[clause_] := Total[2^Cases[Replace[clause, a_And :> List @@ a], Subscript[x, i_Integer] :> i, {0, 1}]]

(* ------------------------------------------------------------------ *)
(* 4. the generator                                                    *)
(* ------------------------------------------------------------------ *)

(* Each public function fills its table from the bottom so that a large k
   does not run into $RecursionLimit. *)

h1[k_Integer?Positive] := (Scan[h1s, Range[k]]; h1s[k])
h2[k_Integer?Positive] := (Scan[h2s, Range[k]]; h2s[k])
h3[k_Integer?Positive] := (Scan[h3s, Range[k]]; h3s[k])

(* High bit.  For k > 3: AND x(k-1) into every clause of h1[k-2], then add
   the clause x0 && x(k-2) && x(k-1). *)
h1s[1] := xk[0]
h1s[2] := xk[0] && xk[1]
h1s[3] := xk[0] && xk[2]
h1s[k_] := h1s[k] = append[h1s[k - 2], xk[k - 1]] || And[xk[0], xk[k - 2], xk[k - 1]]

(* Second bit.  Even k: increment every clause of h2[k-1] except x0 and add
   one new clause.  Odd k: clauses that start x0 && x2 split in two, one with
   x1 injected and one with x2 injected; the others are only incremented. *)
h2New[k_] := And @@ Join[{xk[0], ! xk[1]}, nxkEven[2, k - 2], {xk[k - 1]}]

h2s[1] := False
h2s[2] := xk[0] && ! xk[1]
h2s[3] := xk[0] && xk[1] && ! xk[2]
h2s[k_ /; EvenQ[k]] := h2s[k] = inc[h2s[k - 1], xk[0] -> xk[0]] || h2New[k]
h2s[k_ /; OddQ[k]] := h2s[k] = With[{prev = h2s[k - 1]},
   inc[prev, xk[0] -> xk[0], Except[And[xk[0], xk[2], ___]]] ||
    inc[prev, xk[0] -> xk[0] && xk[1], And[xk[0], xk[2], ___]] ||
    inc[prev, xk[0] -> xk[0] && xk[2], And[xk[0], xk[2], ___]]]

(* Third bit. *)
h3New1[k_ /; EvenQ[k]] := And @@ Join[{xk[0], xk[2]}, xkOdd[3, k - 2], nxk[k - 2, k - 1]]
h3New1[k_ /; OddQ[k]] := And @@ Join[{xk[0], ! xk[1]}, nxkEven[2, k - 3], {xk[k - 2], nxk[k - 1]}]
h3New2[5] := ! xk[2] && ! xk[3] && xk[4]
h3New2[k_ /; EvenQ[k]] := And @@ Join[{! xk[1]}, nxkEven[2, k - 4], xkOdd[k - 3, k - 1]]
h3New2[k_ /; OddQ[k]] := And @@ Join[xkOdd[1, k - 4], {nxk[k - 3]}, {xk[k - 1]}]

h3s[1] := False
h3s[2] := xk[1]
h3s[3] := Or[xk[0] && ! xk[1] && ! xk[2], ! xk[0] && xk[2], xk[1] && xk[2]]
h3s[4] := Or[xk[0] && xk[1] && ! xk[2] && ! xk[3], ! xk[0] && xk[3], ! xk[1] && xk[3], xk[2] && xk[3]]
h3s[5] := Or[xk[0] && ! xk[1] && ! xk[2] && xk[3] && ! xk[4], xk[0] && xk[2] && ! xk[3] && ! xk[4],
   ! xk[0] && xk[4], xk[1] && ! xk[2] && xk[4], xk[2] && xk[3] && xk[4], ! xk[2] && ! xk[3] && xk[4]]
h3s[k_ /; EvenQ[k]] := h3s[k] = With[{prev = h3s[k - 1]},
   inc[prev, xk[0] -> xk[0], Except[And[xk[0], xk[2], ___]]] ||
    inc[prev, xk[0] -> xk[0] && xk[1], And[xk[0], xk[2], ___]] ||
    h3New1[k] || h3New2[k]]
h3s[k_ /; OddQ[k]] := h3s[k] = With[{prev = h3s[k - 1]},
   inc[prev, xk[0] -> xk[0], Except[And[xk[2], ___]]] ||
    append[inc[prev, xk[0] -> xk[0], And[xk[2], ___]], xk[2]] ||
    h3New1[k] || h3New2[k]]

(* Closed form of the high bit, from CollatzLogicGenerator.nb. *)
h1Direct[k_Integer /; k >= 2] := With[{m = k - 1},
  Or @@ (And @@@ Map[xk,
      If[EvenQ[k],
       Table[Sort[With[{s = Prepend[Range[i, m, 2], 0]}, If[i > 1, Append[s, i - 1], s]]], {i, 1, m, 2}],
       Table[Sort[With[{s = Prepend[Range[i + 1, m, 2], 0]}, If[i > 1, Append[s, i], s]]], {i, 1, m, 2}]],
      {2}])]

(* All bits.  The k-1 low output bits of width k are those of width k-1. *)
collatzTLogic[0] = {};
collatzTLogic[k_Integer?Positive] := (Scan[logic, Range[k]]; logic[k])

logic[1] := {xk[0], False}
logic[2] := {xk[0] && xk[1], xk[0] && ! xk[1], xk[1]}
logic[k_] := logic[k] = Join[{h1[k], h2[k], h3[k]}, Drop[logic[k - 1], 2]]

(* ------------------------------------------------------------------ *)
(* 5. evaluation, iteration, proofs                                    *)
(* ------------------------------------------------------------------ *)

eval[expr_, n_Integer?NonNegative] := With[
  {r = expr /. Subscript[x, i_Integer] :> (BitGet[n, i] == 1)},
  If[ListQ[r], FromDigits[Boole[r], 2], r]]

verifyCollatzTLogic[k_Integer?Positive] :=
  With[{l = collatzTLogic[k]}, AllTrue[Range[0, 2^k - 1], eval[l, #] == collatzT[#] &]]

functionForm[expr_, k_Integer?Positive] := With[
  {syms = Table[Symbol["x" <> IntegerString[i]], {i, k - 1, 0, -1}]},
  Function @@ {syms, toSymbols[expr]}]

collatzTFunc[k_Integer?Positive] := functionForm[collatzTLogic[k], k]

substituteBits[l_, inputs_List] := With[{k = Length[inputs]},
  l /. Subscript[x, i_Integer] /; 0 <= i < k :> inputs[[k - i]]]

collatzTMetaFunc[{}] = {};
collatzTMetaFunc[in_List] :=
  (BooleanConvert /@ substituteBits[collatzTLogic[Length[in]], in]) /. {Longest[False ...], a___} :> {a}

collatzProofTrace[k_Integer?Positive] := collatzProofTrace[k, Infinity]
collatzProofTrace[k_Integer?Positive, max_] :=
  NestWhileList[collatzTMetaFunc, xk[k - 1, 0, -1], Length[#] >= k &, 1, max]

collatzProof[k_Integer?Positive] := collatzProof[k, 10 k]
collatzProof[k_Integer?Positive, max_] :=
  Length[NestWhile[collatzTMetaFunc, xk[k - 1, 0, -1], Length[#] >= k &, 1, max]] < k

satisfy[gen_, k_Integer?Positive] := With[{vars = xk[k - 1, 0, -1]},
  Sort[FromDigits[Boole[#], 2] & /@ SatisfiabilityInstances[gen[k], vars, 2^k]]]

cyclesT[m_Integer?NonNegative, k_Integer?NonNegative] := cyclesT[m, k, 2^(k + 1)]
cyclesT[m_Integer?NonNegative, k_Integer?NonNegative, max_Integer?Positive] :=
  Module[{in = xk[k, 0, -1], out, w},
   out = Nest[collatzTMetaFunc, in, m];
   w = Max[Length[out], k + 1];
   DeleteCases[
    Sort[FromDigits[Boole[#], 2] & /@ SatisfiabilityInstances[
       And @@ MapThread[Equivalent, {PadLeft[in, w, False], PadLeft[out, w, False]}], in, max]], 0]]

crossTerms[l_List] := crossTerms[l, 2]
crossTerms[l_List, m_Integer?Positive] := With[{n = Length[l]},
  (n - #) -> BooleanMinimize[And @@ l[[#]]] & /@ Subsets[Range[n], {m}]]

(* ------------------------------------------------------------------ *)
(* 6. truth tables                                                     *)
(* ------------------------------------------------------------------ *)

truthTableLogic[f_, nBits_Integer?Positive, oBits_Integer?Positive] :=
  BooleanFunction[
   Table[IntegerDigits[i, 2, nBits] -> IntegerDigits[f[i], 2, oBits], {i, 0, 2^nBits - 1}] /. {0 -> False, 1 -> True},
   xk[nBits - 1, 0, -1]]

truthTableLogic2[f_, nBits_Integer?Positive, oBits_Integer?Positive] :=
  BooleanFunction[
   Flatten[Table[Join[IntegerDigits[i, 2, nBits], IntegerDigits[j, 2, nBits]] -> IntegerDigits[f[i, j], 2, oBits],
      {i, 0, 2^nBits - 1}, {j, 0, 2^nBits - 1}], 1] /. {0 -> False, 1 -> True},
   Join[xk[nBits - 1, 0, -1], Table[Subscript[y, i], {i, nBits - 1, 0, -1}]]]

transitionRules[k_Integer?Positive] := transitionRules[k] =
  Thread[xk[k, 0, -1] -> truthTableLogic[collatzT, k, k + 1]]

(* ------------------------------------------------------------------ *)
(* 7. machines                                                         *)
(* ------------------------------------------------------------------ *)

fullAdd[a_, b_, ci_] := With[{t = Xor[a, b]}, {Or[And[a, b], And[ci, t]], Xor[t, ci]}]

fullAddVec1[{a_}, {b_}, ci_] := fullAdd[a, b, ci]
fullAddVec1[{a__, a0_}, {b__, b0_}, ci_] := Module[{co, t1},
  {co, t1} = fullAdd[a0, b0, ci];
  BooleanConvert /@ Flatten[{fullAddVec1[{a}, {b}, co], t1}]]

fullAddVec[a_List, b_List] := With[{l = Max[Length[a], Length[b]]},
  fullAddVec1[PadLeft[a, l, False], PadLeft[b, l, False], False]]

shiftRight[l_List] := Most[l]
shiftLeft[l_List] := Append[l, False]

normOr[a_List, b_List] := With[{l = Max[Length[a], Length[b]]},
  MapThread[Or, {PadLeft[a, l, False], PadLeft[b, l, False]}]]

addOne[l_List] := fullAddVec[l, {True}]

leftOddRightEven[l_List] := With[{low = Last[l]},
  (BooleanConvert /@ normOr[(low && #) & /@ shiftLeft[l], (! low && #) & /@ shiftRight[l]]) /.
   {Longest[False ...], a___} :> {a}]

collatzAdderLogic[a_List] := With[{low = Last[a]},
  Take[
   BooleanConvert /@ normOr[
     (low && #) & /@ shiftRight[fullAddVec[fullAddVec[fullAddVec[a, a], a], {True}]],
     (! low && #) & /@ shiftRight[a]],
   -(Length[a] + 1)]]

(* p[i] is True when a flip is pending at wire i, wire 0 being the low wire:
     p[0] = False, p[1] = x0,
     p[i+1] = (x[i] && !p[i]) || (!x[i] && x[i-1] && !p[i-1]).
   Output wire i is x[i+1] XOR p[i+1]. *)
copyFlip[in_List] := Module[{b = Reverse[in], n = Length[in], xx, p},
  xx[i_] := If[0 <= i < n, b[[i + 1]], False];
  p[i_] := p[i] = If[i <= 0, False,
     BooleanMinimize[(xx[i - 1] && ! p[i - 1]) || (! xx[i - 1] && xx[i - 2] && ! p[i - 2])]];
  Reverse@Table[BooleanMinimize[Xor[xx[i + 1], p[i + 1]]], {i, 0, n}]]

(* ------------------------------------------------------------------ *)
(* 8. probabilities                                                    *)
(* ------------------------------------------------------------------ *)

boolProb[expr_] := boolProb[expr, BooleanVariables[expr]]
boolProb[expr_, vars_List] := SatisfiabilityCount[expr, vars]/2^Length[vars]

boolProbInclusionExclusion[False] = 0;
boolProbInclusionExclusion[True] = 1;
boolProbInclusionExclusion[! e_] := 1 - boolProbInclusionExclusion[BooleanConvert[e]]
boolProbInclusionExclusion[e_And] := Times @@ (boolProbInclusionExclusion /@ List @@ BooleanConvert[e])
boolProbInclusionExclusion[Or[a_, b__]] :=
  boolProbInclusionExclusion[a] + boolProbInclusionExclusion[Or[b]] -
   boolProbInclusionExclusion[BooleanConvert[a && Or[b]]]
boolProbInclusionExclusion[_] := 1/2

End[];
EndPackage[];
