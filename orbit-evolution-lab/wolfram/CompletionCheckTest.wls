(* Only the notebook's two trusted loader cells are evaluated. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"CompletionCheck.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`CompletionCheck`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
data=CompletionCheckData[];
check[AssociationQ[data] && Head[viewer]===DynamicModule &&
  Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,"notebook inputs"];
check[Block[{resultsSHA="wrong"},CompletionCheckData[]===$Failed] &&
  read["missing.txt",resultsSHA]===$Failed && Head[panel[$Failed]]===Column,"missing or altered files"];
agents=data["agents"];
check[Lookup[agents,"rule"]==={"accepted","accepted","rejected"} &&
  Lookup[agents,"data"]==={{{}},{{1},{1,0,1,1,1}},Null} &&
  loadAnswer[ReplacePart[First[agents],"id"->"B"]]===$Failed,"verdicts, witnesses and answer digests"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_detail,TrackedSymbols:>{_,_}]]:>HoldComplete[z],$Failed,Infinity];
check[body=!=$Failed && Count[viewer,_SetterBar,Infinity]===2,"answer and field selectors"];
Do[With[{r=agents[[j]],card=Block[{rows=agents,i=j,field=k},ReleaseHold[body]]},
  check[Head[card]===Column && Check[Head[ToBoxes[card,StandardForm]]===TagBox,False] &&
    !FreeQ[card,r["answer"][k]] && !FreeQ[card,Scrollbars->True] && FreeQ[card,_Dynamic|_Button] &&
    !FreeQ[card,If[j===3,r["diagnostic"],ExportString[r["data"],"RawJSON","Compact"->True]]],
    {j,k,"inert text and correct verdict"}]],{j,3},{k,{"check","proof"}}];
Print["Completion check passed both notebook inputs, archive validation and all six answer views."];
End[];
Exit[0];
