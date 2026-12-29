(* Native smoke test. Invoke WolframKernel -noinit -noprompt -script D2CountdownTest.wls.
   Exercise the notebook cells from an unrelated directory, without a front end. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb = Get[FileNameJoin[{here,"D2Countdown.nb"}]];
If[Head[nb] =!= Notebook, Exit[1]];
cells = Cases[nb, Cell[BoxData[b_], "Input", ___] :> ToExpression[b,StandardForm,HoldComplete], Infinity];
If[Length[cells] =!= 2, Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> here];
If[Head[ReleaseHold[Last[cells]]] =!= DynamicModule, Print["Notebook load failed."]; Exit[1]];

Begin["OrbitEvolutionLab`D2Countdown`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["Failed  ", msg]; Exit[1]];
data = readData[snapshot];
check[AssociationQ[data] && validQ[data], "expected four controls"];
check[!validQ[KeyDrop[data,"program"]] && !validQ[Append[data,"cases"->Most[data["cases"]]]], "missing fields"];
check[!validQ[Append[data,"cases"->ConstantArray[First[data["cases"]],4]]], "duplicate case"];
check[!validQ[ReplacePart[data, {Key["cases"],1,Key["rows"],1,2} -> 1]], "changed start emission"];
check[!validQ[ReplacePart[data, {Key["cases"],1,Key["verdict"]} -> "pending"]], "unchecked verdict"];
check[!validQ[ReplacePart[data, {Key["program"],Key["body"],3} -> {"int",1}]], "wrong initial value"];
check[!validQ[ReplacePart[data, {Key["cases"],1,Key["boundary"]} -> 792]], "wrong boundary count"];
check[!validCaseQ[Append[getCase[data,"reset"],"witness"->Null]], "missing refutation"];
check[readData[snapshot<>".missing"] === $Failed && Head[panel[$Failed]] === Style, "missing report"];
check[seedValue["1+2"] === $Failed && seedValue["-1"] === $Failed && seedValue[""] === $Failed &&
  seedValue[IntegerString[2^256]] === $Failed && seedValue[IntegerString[2^256-1]] === 2^256-1, "seed entry"];
check[D2Trace["unknown",1] === $Failed, "unknown scanner"];
sample = D2Trace["original",7];
check[Lookup[sample,"Value"] === {7,6,8,0} && Lookup[sample,"Ones"] === {3,2,1,0} &&
  Lookup[sample,"Width"] === {3,3,4,0} && Lookup[sample,"Left"] === {3,2,1,0}, "worked example"];
check[Lookup[D2Trace["original",63],"Value"][[4]] === 336, "six initial ones"];
check[Lookup[D2Trace["original",0],"Value"] === {0}, "empty word"];
Do[
  c = getCase[data,id];
  expected = If[id === "original", {1,0}, {1,1}];
  check[Lookup[D2Trace[id,1],"Value"] === expected, {id,"seed 1"}];
  check[Head[badge[c]] === Framed && Head[proofView[data["program"],c]] === Column, {id,"proof"}];
  check[AllTrue[Range[0,4],Function[q,AllTrue[{0,1},Function[b,
    Apply[Equal,balance[weights[c],Join[{q,b},c["rows"][[2 q+b+1]]]]]]]]] ===
    (id =!= "broken"), {id,"row law"}];
  Do[
    path = orbit[c,x];
    check[Length[path] === width[x]+1, {id,x,"clock length"}];
    Do[
      r = path[[j]];
      steps = scan[c,r["Value"]];
      check[Length[steps] === r["Width"]+2 && Take[steps[[All,2]],-2] === {0,0} &&
        steps[[1,4]] === 0, {id,x,j,"discard and flush"}];
      check[Head[orbitView[path,j-1]] === Column && Head[scanView[c,r]] === Column,
        {id,x,j,"orbit and scan views"}],
      {j,Length[path]}],
    {x,{0,1,7,63}}],
  {id, Keys[names]}];
check[Last[scan[getCase[data,"original"],1]][[3]] === 2 &&
  Last[scan[getCase[data,"reset"],1]][[3]] === 0, "same weights, different final state"];
Print["D2 countdown workbook passed. Both notebook cells, four controls, all three views and malformed reports checked."];
End[];
Exit[0];
