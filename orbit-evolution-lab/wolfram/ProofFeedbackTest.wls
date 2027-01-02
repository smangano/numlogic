(* Evaluate the notebook from a different directory, including all menu bodies. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"ProofFeedback.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`ProofFeedback`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
data=ProofFeedbackData[];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,"inputs"];
check[Block[{hashes=<||>},ProofFeedbackData[]===$Failed] && renders[view[$Failed]],"broken archive"];
check[Sort[Lookup[data["slots"],"id"]]===Sort[ids],"eight sessions"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,_,_,_,_}]]:>HoldComplete[z],$Failed,Infinity];
show[t_,n_:1,v_:-1] := Block[{tab=t,i=n,j=n,k=n,choice=v},ReleaseHold[body]];
check[body=!=$Failed && renders[show["Comparison"]] && renders[show["Cycles"]] && renders[show["Targets"]] &&
  renders[show["Controls"]] && renders[show["Families"]],"navigation"];
check[(IntegerString[family[#],6,6]& /@ {321,19278,28922,28350})===
  {"031522","031522","031522","031533"},"family labels"];
check[(compare /@ Partition[data["slots"],4])==={{"A",4,0,1,3,0,9},{"B",4,0,0,4,0,6}},
  "published scores"];
check[!FreeQ[show["Families"],"031522"] && !FreeQ[show["Families"],"035513"],"published transfers"];
Do[check[cycleQ[witness[n]] && renders[show["Obstructions",n]] &&
  !FreeQ[show["Obstructions",n],"Why two rules cannot prove this machine"],{"obstructions",n}],{n,6}];
Do[grid=First[matrix[data,indices]];
  check[Dimensions[grid,2]==={Length[indices]+1,9} &&
    Rest[grid[[All,1,1]]]===Join[primary,others][[indices]],"panel order"];
  Do[check[grid[[i+1,j+1]]===outcome[data["slots"][[j]]["panel"][[indices[[i]]]]],"outcome"],
    {j,8},{i,Length[indices]}],{indices,{Range[6],Range[7,30]}}];
Do[sl=data["slots"][[n]];
  screen=show["Examples",n,v];
  check[renders[screen] && !FreeQ[screen,sl["reason"]],{"example",n,v}],
  {n,8},{v,{-1,0,1,16}}];
Do[screen=show["Drafts",n];
  check[renders[screen] && !FreeQ[screen,data["docs"][[n]]["text"]] &&
    FreeQ[draft[data["docs"][[n]]],_Button|_Dynamic],{"inert text",n}],{n,Length[data["docs"]]}];
check[renders[cycleView[{<|"id"->"Example","example"-><||>,"cycles"->{<|"values"->{1,2,5,6},
  "code"->40338,"source"->"author"|>}|>}]],"cycle demonstration"];
check[!wideQ[<|"x"->1,"y"->2,"code"->0|>] && !cycleQ[<|"values"->{1,8},"code"->0|>],"invalid witnesses"];
check[won[<|"panel"->{<|"stage"->"evidence","status"->"proved","seen"->True,"code"->5022|>}|>,primary]==={},
  "no credit for family overlap"];
Print["Passed all tabs, 240 panel entries, example orbits and archived drafts."];
End[];
Exit[0];
