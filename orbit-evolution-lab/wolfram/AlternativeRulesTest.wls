(* Test the two input cells from another directory. No agent source is evaluated. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"AlternativeRules.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`AlternativeRules`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
data=AlternativeRulesData[];
check[validQ[data] && Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,
  "notebook inputs and verified archive"];
check[Block[{resultSHA="wrong"},AlternativeRulesData[]===$Failed] &&
  Block[{cycleSHA="wrong"},AlternativeRulesData[]===$Failed] &&
  Block[{manifestSHA="wrong"},AlternativeRulesData[]===$Failed] && renders[view[$Failed]],"archive failure"];
check[!validQ[ReplacePart[data,"credit"->True]] && !validQ[ReplacePart[data,"spent"->1]] &&
  !validQ[ReplacePart[data,{"agents",2,"main",1,"code"}->First[others]]] &&
  !validQ[ReplacePart[data,{"agents",3,"controls",2,"code"}->First[primary]]],"separate panels"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,_,_}]]:>HoldComplete[z],$Failed,Infinity];
show[t_,n_:1] := Block[{tab=t,i=n,j=n},ReleaseHold[body]];
check[body=!=$Failed && renders[show["Results"]] && renders[show["Controls"]] && renders[show["Methods"]] &&
  AllTrue[ideas,!FreeQ[show["Methods"],Last[#]]&],"navigation"];
Do[grid=First[matrix[data,key]];
  check[Dimensions[grid,2]==={Length[data[key]]+1,5} && Rest[grid[[All,1,1]]]===data[key],"panel size and order"];
  Do[check[grid[[i+1,j+1]]===outcome[data["agents"][[j]][key][[i]]],"outcome"],{j,4},{i,Length[data[key]]}],
  {key,{"main","controls"}}];
(* Independently step each public cycle using the six base-six digits. *)
tick[c_,x_] := Module[{rows=Reverse@IntegerDigits[c,6,6],q=0,out},
  out=Table[With[{e=rows[[2 q+b+1]]},q=Quotient[e,2];Mod[e,2]],
    {b,Join[Reverse@IntegerDigits[x,2],{0,0}]}];
  FromDigits[Reverse@Rest[out],2]];
Do[xs=data["cycles"][[n]];
  check[(tick[primary[[n]],#]& /@ xs)===RotateLeft[xs] &&
    IntegerLength[Max[xs],2]-IntegerLength[Min[xs],2]>1 &&
    !FreeQ[show["Machine",n],cyclePanel[xs]],{"cycle",n}],{n,6}];
Do[screen=show["Machine",n];
  check[renders[screen] && !FreeQ[screen,detail[data,n]],{"machine",n}],{n,30}];
Do[screen=show["Drafts",n];
  check[renders[screen] && !FreeQ[screen,data["docs"][[n]]["text"]] &&
    FreeQ[draft[data["docs"][[n]]],_Button|_Dynamic],{"inert text",n}],{n,Length[data["docs"]]}];
Do[If[StringContainsQ[t["file"],"-rule-"],
  obj=ImportByteArray[ByteArray[ToCharacterCode[t["text"],"UTF8"]],"RawJSON"];
  check[!FreeQ[source[t],obj["proof"]] && !FreeQ[source[t],obj["check"]],"readable Lean"]],{t,data["docs"]}];
check[!caseQ[<|"status"->"diagnostic"|>,<|"stage"->"diagnostic","data"->{},"status"->"proved"|>] &&
  FreeQ[outcome[<|"status"->"check-true"|>],"Verified"],"no diagnostic credit"];
Print["Passed the notebook inputs, two panels, 120 outcomes, 30 machine views and all saved texts."];
End[];
Exit[0];
