here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "GroupingReduction.wl"}]];
nb = Get[FileNameJoin[{here, "GroupingReduction.nb"}]];
If[Head[nb] =!= Notebook, Exit[1]];
Begin["OrbitEvolutionLab`GroupingReduction`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["FAILED ", msg]; Exit[1]];
data = readData[snapshot];
check[AssociationQ[data],"snapshot"];
check[!validQ[Append[data,"walks" -> Rest[data["walks"]]]],"incomplete roster"];
check[Head[GroupingReductionView[]] === DynamicModule && Head[panel[$Failed]] === Style, "widget"];
focus = SelectFirst[data["walks"], #["seed"] == 13 &];
check[record[focus] === 46 && Last[focus["best"]] === 14,"seed 13"];
check[!validWalkQ[Append[focus, "best" -> Reverse[focus["best"]]]],"invalid running minimum"];
Do[
  check[Length[points[w["sizes"]]] === 251,"points"];
  Do[check[Head[plot[w,b,100]] === Graphics && Head[details[w,b]] === Column, {w["seed"], b}],
    {b, Join[{0,record[w],250},w["restarts"]]}],
  {w,data["walks"]}];
End[];
boxes = Cases[nb, Cell[BoxData[b_], "Input", ___] :> ToExpression[b, StandardForm, HoldComplete], Infinity];
ReleaseHold[First[boxes] /. HoldPattern[NotebookDirectory[]] :> here];
If[Head[ReleaseHold[Last[boxes]]] =!= DynamicModule, Exit[1]];
Print["Grouping reduction viewer tests passed."];
Exit[0];
