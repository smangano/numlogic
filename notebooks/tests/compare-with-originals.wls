(* Compares results computed with CollatzBinary.wl against the outputs saved in
   the original notebooks, as they stood before the refactor.

   Run from the repository root with
       wolframscript -file notebooks/tests/compare-with-originals.wls

   Each check names an original notebook, one of its input cells, and the
   equivalent expression in the package.  The script reads the original
   notebook from git (commit `base` below), finds that input cell, takes the
   output cell saved after it, and compares.  The originals wrote bit k as the
   symbol xk; these are mapped to Subscript[x, k] first.

   identical    the saved output and the new result are the same expression
   equivalent   they differ in form but are equal as Boolean functions or numbers
   KNOWN        a difference that is expected and documented (a bug in the original)
   DIFFERENT    anything else; the script then exits with code 1 *)

base = "5b90a96";
here = DirectoryName[ExpandFileName[$InputFileName]];
root = DirectoryName[here, 2];
Get[FileNameJoin[{root, "notebooks", "CollatzBinary.wl"}]];

tmp = CreateDirectory[];
cellsOf[nb_String] := cellsOf[nb] = Module[{file = FileNameJoin[{tmp, nb}], run},
   (* RunProcess drops empty GIT_CONFIG_VALUE_n entries, leaving an invalid
      count in some hosts. Ignore injected options only for this local read. *)
   run = RunProcess[{"git", "-C", root, "show", base <> ":notebooks/" <> nb}, All,
     ProcessEnvironment -> <|"GIT_CONFIG_COUNT" -> "0", "PATH" -> Environment["PATH"]|>];
   If[run["ExitCode"] =!= 0, Print["cannot read ", nb, " at ", base]; Exit[1]];
   Export[file, run["StandardOutput"], "Text", CharacterEncoding -> "ISO8859-1"];
   Cases[Get[file], Cell[BoxData[b_], style : "Input" | "Output", ___] :> {style, b}, Infinity]];

inOrig[f_] := Block[{$Context = "Orig`", $ContextPath = {"System`"}}, f[]];
parseInput[s_String] := inOrig[Function[Quiet@Check[ToExpression[s, InputForm, HoldComplete], $Failed]]];
parseBoxes[b_] := inOrig[Function[Quiet@Check[ToExpression[b, StandardForm, HoldComplete], $Failed]]];

convert[e_] := e //. {
    s_Symbol /; MemberQ[{"Orig`", "$CellContext`"}, Context[s]] && StringMatchQ[SymbolName[s], ("x" | "y") ~~ DigitCharacter ..] :>
     Subscript[Symbol["CollatzBinary`" <> StringTake[SymbolName[s], 1]], FromDigits[StringDrop[SymbolName[s], 1]]],
    s_Symbol /; Context[s] === "Orig`" && MemberQ[{"x", "y"}, SymbolName[s]] :> Symbol["CollatzBinary`" <> SymbolName[s]],
    TableForm[m_List, ___] :> If[AllTrue[m, ListQ[#] && Length[#] == 1 &], m[[All, 1]], m]};

savedOutput[nb_, input_String] := Module[{cells = cellsOf[nb], target = parseInput[input], pos},
   pos = Select[Range[Length[cells] - 1],
     cells[[#, 1]] === "Input" && cells[[# + 1, 1]] === "Output" && parseBoxes[cells[[#, 2]]] === target &, 1];
   If[pos === {}, Missing["NotFound"],
    convert[inOrig[Function[ToExpression[cells[[First[pos] + 1, 2]], StandardForm]]]]]];

boolQ[e_] := MatchQ[e, True | False | _Subscript | _And | _Or | _Not | _Xor];
level[a_, b_] := Which[
   a === b, 2,
   boolQ[a] && boolQ[b], If[TrueQ[TautologyQ[Equivalent[a, b]]], 1, 0],
   NumericQ[a] && NumericQ[b], If[TrueQ[Abs[a - b] <= 10^-9 Max[1, Abs[a]]], 1, 0],
   ! AtomQ[a] && ! AtomQ[b] && Head[a] === Head[b] && Length[a] == Length[b], Min[MapThread[level, {List @@ a, List @@ b}]],
   True, 0];

counts = <|"identical" -> 0, "equivalent" -> 0, "KNOWN" -> 0, "DIFFERENT" -> 0|>;
SetAttributes[{chk, known}, HoldRest];
chk[{nb_, input_}, new_, f_ : Identity] := report[nb, input, new, f, False];
known[{nb_, input_}, new_, f_ : Identity] := report[nb, input, new, f, True];
SetAttributes[report, HoldAll];
report[nb_, input_, new_, f_, expectDifferent_] := Module[{old = savedOutput[nb, input], val, lv, verdict},
   If[MissingQ[old], counts["DIFFERENT"]++; Print["DIFFERENT   ", nb, "   ", input, "   (no such input with a saved output)"]; Return[]];
   val = TimeConstrained[new, 600, $TimedOut];
   lv = level[f[old], f[val]];
   verdict = Which[expectDifferent && lv == 0, "KNOWN", expectDifferent, "DIFFERENT", lv == 2, "identical", lv == 1, "equivalent", True, "DIFFERENT"];
   counts[verdict]++;
   Print[StringPadRight[verdict, 12], nb, "   ", StringTake[input, UpTo[90]]];
   If[verdict === "DIFFERENT",
    Print["      saved: ", Short[f[old], 3]]; Print["      new:   ", Short[f[val], 3]];
    If[expectDifferent, Print["      (expected a difference here, but the results agree)"]]]];

strip = # /. {Longest[False ...], a___} :> {a} &;
asSet = Sort;
vars[k_] := xk[k - 1, 0, -1];

(* ---- CollatzConsise ---- *)
c = "CollatzConsise.nb";
chk[{c, "xk[{1,7,9}]"}, xk[{1, 7, 9}]];
chk[{c, "nxk[0,3]"}, nxk[0, 3]];
chk[{c, "nxkEven[1,7]"}, nxkEven[1, 7]];
chk[{c, "xkOdd[1,7]"}, xkOdd[1, 7]];
Do[With[{k = k}, chk[{c, "h1[" <> ToString[k] <> "]"}, h1[k]]], {k, 4, 6}];
Do[With[{k = k}, chk[{c, "h2[" <> ToString[k] <> "]"}, h2[k]]], {k, 2, 6}];
Do[With[{k = k}, chk[{c, "h3[" <> ToString[k] <> "]"}, h3[k]]], {k, 1, 6}];
chk[{c, "h3New2[6]"}, CollatzBinary`Private`h3New2[6]];
chk[{c, "BooleanConvert[h2[10] && h1[10]]"}, BooleanConvert[h2[10] && h1[10]]];
chk[{c, "collatzTLogic[10]//TableForm"}, collatzTLogic[10]];
chk[{c, "eval[collatzTLogic[12], 1111]"}, eval[collatzTLogic[12], 1111]];
chk[{c, "eval[collatzTLogic[17], 99999]== collatzT[99999]"}, eval[collatzTLogic[17], 99999] == collatzT[99999]];
chk[{c, "collatzTMetaFunc[xk[2,0,-1]]"}, collatzTMetaFunc[xk[2, 0, -1]]];
chk[{c, "collatzTMetaFunc[collatzTMetaFunc[{x2,x1,x0}]]"}, collatzTMetaFunc[collatzTMetaFunc[xk[2, 0, -1]]]];
chk[{c, "eval[collatzTMetaFunc[collatzTMetaFunc[{x2,x1,x0}]],7]"}, eval[collatzTMetaFunc[collatzTMetaFunc[xk[2, 0, -1]]], 7]];
chk[{c, "NestList[collatzTMetaFunc, {x2,x1,x0}, 12]//TableForm"}, NestList[collatzTMetaFunc, xk[2, 0, -1], 12]];
chk[{c, "NestList[collatzT, 7, 12]"}, NestList[collatzT, 7, 12]];
chk[{c, "BooleanConvert[ h1[99] && h2[99]]"}, BooleanConvert[h1[99] && h2[99]]];
chk[{c, "collatzProof[10]"}, collatzProof[10]];
chk[{c, "satisfy[h1,8]"}, satisfy[h1, 8], asSet];
chk[{c, "satisfy[h2,8]"}, satisfy[h2, 8], asSet];
chk[{c, "satisfy[Not[h1[#]]&&Not[h2[#]]&,8]"}, satisfy[! h1[#] && ! h2[#] &, 8], asSet];
chk[{c, "cyclesT[5,10]"}, cyclesT[5, 10]];
chk[{c, "Nest[collatzTMetaFunc, xk[4,0,-1],5]//TableForm"}, Nest[collatzTMetaFunc, xk[4, 0, -1], 5]];

(* ---- CollatzFinal and ProofOfCollatz: the same generator in the older xk-symbol notation ---- *)
c = "CollatzFinal.nb";
chk[{c, "high1[7]"}, h1[7]];
chk[{c, "high2[7]"}, h2[7]];
chk[{c, "high3[7]"}, h3[7]];
chk[{c, "high1[8]"}, h1[8]];
chk[{c, "collatzLogic[5]"}, collatzTLogic[5]];
chk[{c, "eval[collatzLogic[32], 1000001]"}, eval[collatzTLogic[32], 1000001]];
chk[{c, "BooleanMinimize[high1[20] && high2[20]]"}, BooleanMinimize[h1[20] && h2[20]]];
chk[{c, "Table[eval[collatzLogic[7], i], {i,1,2^7-1}] == Table[collatzT[i], {i,1,2^7-1}]"}, Table[eval[collatzTLogic[7], i], {i, 1, 2^7 - 1}] == Table[collatzT[i], {i, 1, 2^7 - 1}]];
chk[{c, "collatzProof[4][[2,1,All,1]]"}, First /@ Rest[collatzProofTrace[4]]];
c = "ProofOfCollatz.nb";
chk[{c, "collatzLogic[3]"}, collatzTLogic[3]];
chk[{c, "collatzLogic[4]"}, collatzTLogic[4]];
chk[{c, "high2[5]"}, h2[5]];
chk[{c, "Table[BooleanConvert[high1[i] && high2[i] ], {i,1,50}]"}, Table[BooleanConvert[h1[i] && h2[i]], {i, 1, 50}]];
chk[{c, "Table[eval[collatzLogic[10],i], {i,1,2^10-1}] == Table[collatzT[i], {i,1,2^10-1}]"}, verifyCollatzTLogic[10]];

(* ---- truth tables: CollatzLogic, CollatzPatterns, CollatzProofs ---- *)
c = "CollatzLogic.nb";
Do[With[{k = k}, chk[{c, "rules" <> ToString[k] <> " = MapThread[Rule,{Symbol[\"x\"<> ToString[#]]&/@Range[" <> ToString[k] <> ",0,-1],findBooleanFunctions1[collatzT," <> ToString[k] <> "," <> ToString[k + 1] <> "]}]"}, transitionRules[k]]], {k, 1, 6}];
c = "CollatzPatterns.nb";
chk[{c, "Sort[Sort/@Sort[high2[11]]] ==Sort/@Sort[ List@@Last[rules11[[2]]]]"}, Sort[Sort /@ (List @@ h2[11])] === Sort[Sort /@ (List @@ transitionRules[11][[2, 2]])]];
chk[{c, "Sort/@ Sort[high3[8]]  == Sort/@ Sort[List@@Last[rules8[[3]]]]"}, Sort[Sort /@ (List @@ h3[8])] === Sort[Sort /@ (List @@ transitionRules[8][[3, 2]])]];
chk[{c, "high3New1[9]"}, CollatzBinary`Private`h3New1[9]];
chk[{c, "high3New2[11]"}, CollatzBinary`Private`h3New2[11]];
chk[{c, "List@@Last[rules10[[3]]]"}, List @@ transitionRules[10][[3, 2]], asSet];
c = "CollatzProofs.nb";
chk[{c, "{x0&&x2,x0&&x1&&!x2,(x0&&!x1&&!x2)||(!x0&&x2)||(x1&&x2),x1}/. {x0->True, x2->True}"}, BooleanMinimize /@ substituteBits[truthTableLogic[collatzT, 3, 4], {True, xk[1], True}]];
chk[{c, "IntegerDigits[#,2]& /@ {collatzT[3], collatzT[2]}"}, IntegerDigits[#, 2] & /@ {collatzT[3], collatzT[2]}];

(* ---- buckets ---- *)
c = "CollatzJacobsthalNumbers.nb";
chk[{c, "ft[b2n[5]]"}, collatzT[bucket[5]]];
chk[{c, "n2b[ft[b2n[8]]]"}, bucketIndex[collatzT[bucket[8]]]];
Do[With[{k = k}, chk[{c, "Tally[n2b[ft[b2n[" <> ToString[k] <> "]]]]"}, Tally[bucketIndex[collatzT[bucket[k]]]]]], {k, {1, 2, 3, 4, 8}}];
chk[{c, "case3[8]"}, bucketCaseCount[8, 3]];
chk[{c, "case2[8]"}, bucketCaseCount[8, 2]];
chk[{c, "Table[case3[n], {n,1,20}]"}, Table[bucketCaseFormula[n, 3], {n, 1, 20}], Rest];
chk[{c, "Table[case2[n], {n,1,20}]"}, Table[bucketCaseFormula[n, 2], {n, 1, 20}], Rest];
known[{c, "Table[case3[n], {n,1,20}]"}, Table[bucketCaseCount[n, 3], {n, 1, 20}], First];
known[{c, "Table[case2[n], {n,1,20}]"}, Table[bucketCaseCount[n, 2], {n, 1, 20}], First];
known[{c, "c2[7]"}, bucketCaseCount[7, 2]];
chk[{c, "case2[7]"}, bucketCaseCount[7, 2]];
chk[{c, "case[1023]"}, bucketCase[1023]];
chk[{c, "case[19]"}, bucketCase[19]];
c = "CollatzJacobsthalNumbers-scratch.nb";
chk[{c, "ftStop[27]"}, stoppingTime[27]];
chk[{c, "ftList[31]"}, collatzListT[31]];
chk[{c, "s[27]"}, N[excursion[27]]];
chk[{c, "Table[fa[x],{x,1,14}]"}, Table[bucketCaseFormula[n, 3], {n, 1, 14}]];
chk[{c, "classify[2047]"}, bucketCase[2047] - 1];
Do[With[{n = n}, chk[{c, "Last@@@ftc[" <> ToString[n] <> "]"}, With[{w = bucketCasesToReturn[n] - 1}, Prepend[w, First[w]]]]], {n, {1023, 1025, 1027}}];
chk[{c, "Table[Length[classifyTrans[n, 2, 0]],{n,1,16}]"}, Table[Length[bucketTransitions[n, 3, 1]], {n, 1, 16}]];
chk[{c, "Table[Length[classifyTrans[n, 2, 1]],{n,1,16}]"}, Table[Length[bucketTransitions[n, 3, 2]], {n, 1, 16}]];
chk[{c, "Table[Length[classifyTrans[n, 2, 2]],{n,1,16}]"}, Table[Length[bucketTransitions[n, 3, 3]], {n, 1, 16}]];

(* ---- probabilities ---- *)
c = "BoolProb.nb";
chk[{c, "p[Or[x1,x2,x3]]"}, boolProb[xk[1] || xk[2] || xk[3]]];
chk[{c, "p[Not[x0]|| (Not[x1]&&Not[x2])]"}, boolProb[! xk[0] || (! xk[1] && ! xk[2])]];
chk[{c, "pp[high1[8],8]//N"}, N[boolProb[h1[8], vars[8]]]];
chk[{c, "Table[p[high1[i]] ,{i,3,32}]*2."}, Table[2. boolProb[h1[i], vars[i]], {i, 3, 32}]];
chk[{c, "Table[p[high2[i]] ,{i,3,32}]*2."}, Table[2. boolProb[h2[i], vars[i]], {i, 3, 32}]];
known[{c, "p/@ {x0&&x2,x0&&x1&&!x2,(x0&&!x1&&!x2)||(!x0&&x2)||(x1&&x2),x1}"}, N[boolProb[#, vars[3]] & /@ collatzTLogic[3]]];

(* ---- machines ---- *)
c = "InfiniteBooleanMachines.nb";
chk[{c, "fullAddVec[{x1,x0}, {True}]"}, fullAddVec[xk[{1, 0}], {True}]];
chk[{c, "fullAddVec[{x2,x1,x0}, {True}]"}, fullAddVec[xk[{2, 1, 0}], {True}]];
chk[{c, "fullAddVec[{x5,x4, x3, x2,x1,x0}, {True}]"}, fullAddVec[xk[5, 0, -1], {True}]];
chk[{c, "shiftLeft[{x1,x0}]"}, shiftLeft[xk[{1, 0}]]];
chk[{c, "leftOddRightEvenAnd[{True, True, True}]"}, leftOddRightEven[{True, True, True}]];
chk[{c, "leftOddRightEvenAnd[leftOddRightEvenAnd[{True, True, True}]]"}, leftOddRightEven[leftOddRightEven[{True, True, True}]], strip];
chk[{c, "leftOddRightEvenAnd[leftOddRightEvenAnd[{True, True, False}]]"}, leftOddRightEven[leftOddRightEven[{True, True, False}]], strip];
known[{c, "leftOddRightEvenAnd[{x2,x1,x0}]"}, leftOddRightEven[xk[{2, 1, 0}]]];
c = "ProvingCollatzRecurrence.nb";
chk[{c, "fullAdd[False,False,True]"}, fullAdd[False, False, True]];
chk[{c, "collatzLogicProof[{x1,x0}]"}, collatzAdderLogic[xk[{1, 0}]], strip];
chk[{c, "collatzLogicProof[{x2,x1,x0}]"}, collatzAdderLogic[xk[{2, 1, 0}]], strip];
chk[{c, "collatzLogicProof[{x3,x2,x1,x0}]"}, collatzAdderLogic[xk[{3, 2, 1, 0}]], strip];
chk[{c, "collatzLogicProof[xk[2,0,-1]]"}, collatzAdderLogic[xk[2, 0, -1]], strip];
c = "BooleanAdder.nb";
chk[{c, "fullAddVec[{x2,x1,x0}, {y2,y1,y0}]//TableForm"}, fullAddVec[xk[{2, 1, 0}], Table[Subscript[y, i], {i, 2, 0, -1}]]];
c = "CollatzCycles.nb";
(* CollatzCycles.nb has no definitions of its own; its saved output came from a session whose
   collatzTMetaFunc was not the one in CollatzConsise.nb (the high-bit formulas lack x0).  The
   package's iteration is checked against arithmetic in the tests "logical-iteration". *)
known[{c, "First /@ NestList[collatzTMetaFunc, xk[6,0,-1], 10]//TableForm"}, First /@ NestList[collatzTMetaFunc, xk[6, 0, -1], 10]];

(* negative control: the comparison must be able to fail *)
If[level[h1[5], h2[5]] =!= 0 || level[{1, 2}, {1, 3}] =!= 0 || level[xk[0] && xk[1], xk[1] && xk[0]] =!= 1,
  Print["DIFFERENT   the comparison itself is broken"]; counts["DIFFERENT"]++];

Print[];
Print[counts["identical"], " identical, ", counts["equivalent"], " equivalent, ", counts["KNOWN"],
  " known differences, ", counts["DIFFERENT"], " unexplained."];
Exit[If[counts["DIFFERENT"] == 0, 0, 1]]
