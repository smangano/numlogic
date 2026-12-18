(* Tests for notebooks/CollatzBinary.wl.  Run with
       wolframscript -file notebooks/tests/run-tests.wls
   These replace the MUnit notebooks ColatzTes.nb and ColatzTest.nb. *)

equivQ[a_List, b_List] := Length[a] == Length[b] && And @@ MapThread[TautologyQ[Equivalent[#1, #2]] &, {a, b}]
equivQ[a_, b_] := TautologyQ[Equivalent[a, b]]
bitsOf[n_, k_] := (# == 1 &) /@ IntegerDigits[n, 2, k]
valueOf[l_List] := FromDigits[Boole[l], 2]

(* numbers *)
VerificationTest[collatzT[Range[10]], {2, 1, 5, 2, 8, 3, 11, 4, 14, 5}, TestID -> "collatzT"]
VerificationTest[collatz[Range[6]], {4, 1, 10, 2, 16, 3}, TestID -> "collatz"]
VerificationTest[collatzList[18], {18, 9, 28, 14, 7, 22, 11, 34, 17, 52, 26, 13, 40, 20, 10, 5, 16, 8, 4, 2, 1}, TestID -> "collatzList"]
VerificationTest[collatzListT[7], {7, 11, 17, 26, 13, 20, 10, 5, 8, 4, 2, 1}, TestID -> "collatzListT"]
VerificationTest[{stoppingTime[7], stoppingTime[27], stoppingTime[1]}, {7, 59, Infinity}, TestID -> "stoppingTime"]
VerificationTest[excursion[27], 4616/27, TestID -> "excursion"]
VerificationTest[{lowBits[45, 3], highBits[45, 3], zeroDigits[45]}, {5, 5, 2}, TestID -> "bits"]

(* buckets *)
VerificationTest[Table[bucketCaseCount[8, c], {c, 3}], {64, 21, 43}, TestID -> "bucket-8"]
VerificationTest[Table[bucketCaseCount[n, c] == bucketCaseFormula[n, c], {n, 1, 16}, {c, 3}] // Flatten // Union, {True}, TestID -> "bucket-formulas"]
VerificationTest[bucketIndex[{1, 2, 7, 8}], {1, 2, 3, 4}, TestID -> "bucketIndex"]
VerificationTest[bucketCases[7], {3, 3, 2, 1, 3, 1, 1, 3, 1, 1, 1}, TestID -> "bucketCases"]
VerificationTest[Table[jacobsthal[n], {n, 0, 8}], {0, 1, 1, 3, 5, 11, 21, 43, 85}, TestID -> "jacobsthal"]

(* literal tools *)
VerificationTest[{xk[1], xk[{1, 7}], nxk[0, 1], xkOdd[1, 5], nxkEven[1, 4]},
  {Subscript[x, 1], {Subscript[x, 1], Subscript[x, 7]}, {! Subscript[x, 0], ! Subscript[x, 1]},
   {Subscript[x, 1], Subscript[x, 3], Subscript[x, 5]}, {! Subscript[x, 2], ! Subscript[x, 4]}}, TestID -> "literals"]
VerificationTest[inc[xk[0] && xk[1]], xk[1] && xk[2], TestID -> "inc-1"]
VerificationTest[inc[xk[0] && xk[1], xk[0] -> xk[0]], xk[0] && xk[2], TestID -> "inc-2"]
VerificationTest[inc[(xk[0] && xk[1] && xk[3]) || (xk[0] && ! xk[2]), xk[0] -> xk[0], And[xk[0], xk[1], ___]],
  xk[0] && xk[2] && xk[4], TestID -> "inc-3"]
VerificationTest[append[(xk[0] && xk[1] && xk[3]) || (xk[0] && ! xk[2]), xk[4]],
  (xk[0] && xk[1] && xk[3] && xk[4]) || (xk[0] && ! xk[2] && xk[4]), TestID -> "append"]
VerificationTest[fromSymbols[toSymbols[collatzTLogic[12]]] === collatzTLogic[12], True, TestID -> "symbols-roundtrip"]
VerificationTest[clauseToInteger[xk[0] && xk[2] && ! xk[3]], 5, TestID -> "clauseToInteger"]

(* the generator against arithmetic *)
VerificationTest[Table[verifyCollatzTLogic[k], {k, 1, 12}] // Union, {True}, TestID -> "generator-exhaustive-1-12"]
VerificationTest[SeedRandom[1]; Union@Flatten@Table[
    With[{l = collatzTLogic[k]}, Table[With[{n = RandomInteger[{2^(k - 1), 2^k - 1}]}, eval[l, n] == collatzT[n]], {200}]],
    {k, {17, 32, 64, 100}}], {True}, TestID -> "generator-random-wide"]
VerificationTest[eval[collatzTLogic[17], 99999] == collatzT[99999], True, TestID -> "generator-99999"]
VerificationTest[Length /@ (collatzTLogic /@ Range[0, 6]), {0, 2, 3, 4, 5, 6, 7}, TestID -> "generator-lengths"]
VerificationTest[Table[equivQ[h1[k], h1Direct[k]], {k, 2, 24}] // Union, {True}, TestID -> "h1Direct"]
VerificationTest[Table[SatisfiabilityCount[h1[k], xk[k - 1, 0, -1]] == bucketCaseFormula[k, 3], {k, 2, 40}] // Union, {True}, TestID -> "h1-count-is-case-3"]
VerificationTest[Table[SatisfiabilityCount[h2[k] && xk[k - 1], xk[k - 1, 0, -1]] == bucketCaseFormula[k, 2], {k, 2, 30}] // Union, {True}, TestID -> "h2-count-is-case-2"]
VerificationTest[Table[SatisfiableQ[h1[k] && h2[k]], {k, 1, 40}] // Union, {False}, TestID -> "h1-excludes-h2"]
VerificationTest[satisfy[h1, 5], {21, 23, 25, 27, 29, 31}, TestID -> "satisfy"]
VerificationTest[LeafCount[h3[400]] > 0, True, TestID -> "no-recursion-limit"]

(* truth tables and adders give the same formulas *)
VerificationTest[Table[equivQ[truthTableLogic[collatzT, k, k + 1], collatzTLogic[k]], {k, 1, 10}] // Union, {True}, TestID -> "truth-table-equals-generator"]
VerificationTest[Table[equivQ[collatzAdderLogic[xk[k - 1, 0, -1]], collatzTLogic[k]], {k, 1, 10}] // Union, {True}, TestID -> "adder-equals-generator"]
VerificationTest[First /@ transitionRules[3], xk[3, 0, -1], TestID -> "transitionRules"]
VerificationTest[Table[valueOf[truthTableLogic2[Plus, 3, 4] /. Thread[Join[xk[2, 0, -1], Table[Subscript[y, i], {i, 2, 0, -1}]] -> Join[bitsOf[a, 3], bitsOf[b, 3]]]] == a + b, {a, 0, 7}, {b, 0, 7}] // Flatten // Union, {True}, TestID -> "truthTableLogic2"]

(* iteration *)
VerificationTest[Union@Flatten@Table[eval[Nest[collatzTMetaFunc, xk[6, 0, -1], m], n] == Nest[collatzT, n, m], {m, 0, 10}, {n, 0, 127}], {True}, TestID -> "logical-iteration-7-bits"]
VerificationTest[Union@Flatten@Table[eval[Nest[collatzTMetaFunc, xk[4, 0, -1], m], n] == Nest[collatzT, n, m], {m, 0, 6}, {n, 0, 31}], {True}, TestID -> "logical-iteration"]
VerificationTest[Table[collatzProof[k, 200], {k, 2, 6}],
  Table[AnyTrue[Range[0, 200], Function[m, Max[Nest[collatzT, Range[0, 2^k - 1], m]] < 2^(k - 1)]], {k, 2, 6}], TestID -> "collatzProof"]
VerificationTest[{cyclesT[2, 6], cyclesT[3, 6]}, {{1, 2}, {}}, TestID -> "cyclesT"]
VerificationTest[collatzTFunc[3][True, True, True], bitsOf[11, 4], TestID -> "collatzTFunc"]
VerificationTest[Length[crossTerms[collatzTLogic[5]]], 15, TestID -> "crossTerms"]
VerificationTest[Union[Last /@ crossTerms[Take[collatzTLogic[9], 2]]], {False}, TestID -> "crossTerms-high"]

(* machines *)
VerificationTest[Union@Table[valueOf[addOne[bitsOf[n, 6]]] == n + 1, {n, 0, 63}], {True}, TestID -> "addOne"]
VerificationTest[Union@Flatten@Table[valueOf[fullAddVec[bitsOf[a, 4], bitsOf[b, 5]]] == a + b, {a, 0, 15}, {b, 0, 31}], {True}, TestID -> "fullAddVec"]
VerificationTest[Union@Table[valueOf[leftOddRightEven[bitsOf[n, 5]]] == If[OddQ[n], 2 n, n/2], {n, 0, 31}], {True}, TestID -> "leftOddRightEven"]
VerificationTest[Union@Table[valueOf[collatzAdderLogic[bitsOf[n, 8]]] == collatzT[n], {n, 0, 255}], {True}, TestID -> "collatzAdderLogic-numeric"]
VerificationTest[{leftOddRightEven[leftOddRightEven[{True, True, True}]], Length[leftOddRightEven[xk[2, 0, -1]]]}, {{True, True, True}, 4}, TestID -> "leftOddRightEven-strip"]
VerificationTest[copyFlip[{True, False, True, True}], {True, True, True, False, False}, TestID -> "copyFlip"]
VerificationTest[valueOf /@ NestList[copyFlip, bitsOf[11, 4], 3], {11, 28, 58, 11}, TestID -> "copyFlip-cycle"]

(* probabilities *)
VerificationTest[boolProb[h1[8], xk[7, 0, -1]], 43/256, TestID -> "boolProb"]
VerificationTest[Table[boolProbInclusionExclusion[h[k]] == boolProb[h[k], xk[k - 1, 0, -1]], {h, {h1, h2, h3}}, {k, 3, 9}] // Flatten // Union, {True}, TestID -> "boolProb-two-ways"]
