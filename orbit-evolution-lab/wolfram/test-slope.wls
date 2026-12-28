here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "DirectedSlope.wl"}]];
nb = Get[FileNameJoin[{here, "DirectedSlope.nb"}]];
If[Head[nb] =!= Notebook, Exit[1]];
Begin["OrbitEvolutionLab`DirectedSlope`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["FAILED ", msg]; Exit[1]];
data = readData[snapshot];
check[AssociationQ[data],"snapshot"];
rows = data["cycle"];
states = statePoints[rows];
rates = ratePoints[rows];
next = {30, Log10[N[data["nextStates"]]]};
check[Length[states] == 30 && Round[10^Last[Last[states]]] == 902390 &&
  data["nextStates"] === 1354627, "last measured and next sizes"];
check[rates === Transpose[{Range[0,29],Join[{1,1},ConstantArray[1/4,28]]}], "rate plateau"];
beams = SortBy[data["beams"], #["cap"] &];
check[Lookup[beams,"cap"] === {1024,65536} && Lookup[beams,"maxStates"] === {1024,1644} &&
  Head[beamTable[beams]] === Grid, "caps and observed sizes"];
check[!validQ[Append[data,"cycle" -> Most[rows]]], "incomplete cycle"];
check[!validQ[Append[data,"beams" -> {First[beams],First[beams]}]], "duplicate policy"];
check[!validQ[KeyDrop[data,"nextStates"]], "missing next size"];
check[!validBeamQ[Append[First[beams],"maxStates" -> 1025]], "peak exceeds cap"];
check[Head[DirectedSlopeView[]] === DynamicModule && Head[panel[$Failed]] === Style, "widget"];
Do[
  plots = Cases[charts[states,rates,next,s],_Graphics,Infinity];
  check[Length[plots] == 2 && !FreeQ[First[plots],Point[next]] &&
    FreeQ[Last[plots],Point[next]] && !FreeQ[Last[plots],Point[rates[[s+1]]]] &&
    Head[details[rows[[s+1]]]] === Row, {"selection",s}],
  {s,0,29}];
End[];
boxes = Cases[nb, Cell[BoxData[b_], "Input", ___] :> ToExpression[b, StandardForm, HoldComplete], Infinity];
ReleaseHold[First[boxes] /. HoldPattern[NotebookDirectory[]] :> here];
If[Head[ReleaseHold[Last[boxes]]] =!= DynamicModule, Exit[1]];
Print["Directed slope viewer tests passed."];
Exit[0];
