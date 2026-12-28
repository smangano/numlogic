(* Check paired outcomes and the notebook from the saved summary alone. *)
here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "MatchedGrouping.wl"}]];
nb = Get[FileNameJoin[{here, "MatchedGrouping.nb"}]];
If[Head[nb] =!= Notebook, Exit[1]];
Begin["OrbitEvolutionLab`MatchedGrouping`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["FAILED: ", msg]; Exit[1]];
check[tail[0,0] === 1 && tail[6,1] === 1/16 && tail[5,0] === 1/32 && tail[0,5] === 1,
  "one-sided test"];
check[verdict[1/16] === verdict[1] && verdict[1/32] =!= verdict[1], "threshold"];
data = readData[snapshot];
check[AssociationQ[data], "missing or inconsistent summary"];
check[validQ[Append[data, "runs" -> Reverse[data["runs"]]]], "run order independence"];
check[!validQ[Append[data, "runs" -> Rest[data["runs"]]]], "missing run"];
check[!validQ[Append[data, "paired" -> Append[data["paired"], "p_den" -> 0]]], "invalid p"];
check[!validQ[Append[data, "word" -> {}]], "wrong target"];
check[Head[panel[$Failed]] === Style && Head[MatchedGroupingView[]] === DynamicModule, "widget"];
pairs = pairRows[data["runs"]];
check[Head[summary[pairs, data["direct"]["states"]]] === Column, "summary"];
check[Length[pairs] == 16 && And @@ Table[
  Lookup[pairs[[i]], "arm"] === arms && Lookup[pairs[[i]], "seed"] === {i+7,i+7}, {i,16}], "pair order"];
Do[
  displayAll = comparison[pairs, metric, False];
  check[Head[displayAll] === Grid && Length[First[displayAll]] == 17, metric];
  limited = comparison[pairs, metric, True];
  n = Total[Take[tally[pairs],2]];
  check[If[n == 0, Head[limited] === Style, Head[limited] === Grid && Length[First[limited]] == n+1],
    {metric, "paired display"}], {metric, First /@ metrics}];
check[Head[markers[{Null, Null}, 20000]] === Graphics &&
      Head[markers[{1, 20000}, 20000]] === Graphics, "no hits and boundary hits"];
End[];
boxes = Cases[nb, Cell[BoxData[b_], "Input", ___] :> ToExpression[b, StandardForm, HoldComplete], Infinity];
ReleaseHold[First[boxes] /. HoldPattern[NotebookDirectory[]] :> here];
If[Head[ReleaseHold[Last[boxes]]] =!= DynamicModule, Exit[1]];
Print["Matched grouping viewer tests passed."];
Exit[0];
