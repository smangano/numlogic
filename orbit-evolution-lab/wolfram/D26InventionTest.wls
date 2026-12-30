(* Evaluate the two trusted input cells with an unrelated working directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D26Invention.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];

Begin["OrbitEvolutionLab`D26Invention`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && D26InventionData[reportFile<>".missing"]===$Failed &&
  Head[D26InventionView[reportFile<>".missing"]]===Column,"notebook cells and missing data"];
data=D26InventionData[];
cases=AssociationThread[(#["task"]["name"]& /@ data["cases"]),data["cases"]];
library=data["library"];totals=summary[data["cases"]];
train=raw[trainFile];
check[Length[cases]===100 && Length[methods]===7 && Length[helpers]===16 &&
  Lookup[library,"gain"]==={47,29,13,3,2,2} && train["summary"]["covered"]===96 &&
  Lookup[Take[library,4],"recipe"]==={{7,6,-1},{5,4,-1},{3,2,-1},{9,8,-1}},
  "frozen gap recipes and training counts"];
check[!trainQ[ReplacePart[train,{Key["library"],1,Key["gain"]}->1]],"changed training gain"];
check[AllTrue[train["cases"],Function[u,proofQ[u["task"],u["base"],u["reference"]] &&
  AllTrue[u["base"],obstructionQ[u["task"],#]&]]],"training obstructions and reference checks"];
(* Cross-check the optimized threshold and residue test against all 1,650
   raw guarded conditions on an original and a deliberately separable point. *)
allAtoms=Flatten[Table[Join[{s},v,md],{s,{-1,0,1}},{v,vectors},
  {md,Join[Thread[{0,Range[-2,3]}],Tuples[{{2},{0,1}}],Tuples[{{3},{0,1,2}}]]}],2];
direct[ys_,p_] := AllTrue[allAtoms,Function[a,test[a,p]=!=False ||
  AnyTrue[ys,test[a,#]===False&]]];
u=First[train["cases"]];b=Last[u["base"]];xs=points[u["task"],b];
check[Length[allAtoms]===1650 && direct[xs,b["point"]] && admittedQ[xs,b["point"]] &&
  !direct[xs,{0,8,-2,0}] && !admittedQ[xs,{0,8,-2,0}],"direct cross-check of admission"];

(* Exercise the saved controls through their held Dynamic expressions. *)
body=FirstCase[viewer,HoldPattern[Dynamic[m_Module,___]]:>HoldComplete[m],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,id_,choice_:"learned",part_:body] := Block[{target=id,tab=which,method=choice},ReleaseHold[part]];
grids[x_] := Cases[x,Grid[g_,___]:>Rest[g],Infinity];
activate[x_] := With[{held=FirstCase[x,HoldPattern[Button[_,action_,___]]:>HoldComplete[action],$Failed,Infinity]},
  Block[{tab="",target="",method=""},ReleaseHold[held];{tab,target,method}]];
Do[check[Check[MemberQ[{Column,DynamicModule},Head[show[z,id,m]]],False],{z,id,m}],
  {z,tabs},{id,{"B001","B100"}},{m,{"learned",reference}}];
go=FirstCase[show["Proof","B001","learned",controls],
  HoldPattern[InputField[Dynamic[_,f_],String,___]]:>f,$Failed,Infinity];
check[Block[{target=""},go["b100"];go["A001"];go["unknown"];target]==="B100","test machine ID"];
firstID=First[won[cases,"learned"]];unit=cases[firstID];t0=unit["task"];
overview=First[grids[show["Comparison",firstID]]];
check[activate[{overview[[1,3]]}]==={"Proof",firstID,"learned"},"coverage jump"];
orig=First[grids[show["Origins",firstID]]];
check[Length[orig]===Length[library]+1 &&
   First[activate[{First[Select[orig,#[[4]]>0&]][[5]]}]]==="Proof","origins and example jump"];
rules=FirstCase[show["Library",firstID],HoldPattern[Dynamic[d_derive,___]]:>HoldComplete[d],$Failed,Infinity];
Do[check[Block[{i=j},Check[Head[ReleaseHold[rules]]===Column,False]],{"rule",j}],{j,Length[library]}];
testFailure=FirstCase[show["Base failure",firstID],HoldPattern[Dynamic[a_With,___]]:>HoldComplete[a],$Failed,Infinity];
Do[check[Block[{i=j},Check[Length[grids[ReleaseHold[testFailure]]]===2,False]],{"witness",j}],{j,Length[helpers]}];
testWord=FirstCase[show["Word trace",firstID],HoldPattern[Dynamic[a_wordView,___]]:>HoldComplete[a],$Failed,Infinity];
check[Block[{bits="0101"},Length[First[grids[ReleaseHold[testWord]]]]===5] &&
  Block[{bits="0+1"},Head[ReleaseHold[testWord]]===Style],"word trace and literal input"];
badCase[change_] := !TrueQ[caseQ[ReplacePart[unit,change],library]];
check[badCase[{Key["base"],1,Key["word"]}->{}] &&
  badCase[{Key["base"],2,Key["point"]}->{0,2,1,0}] &&
  badCase[{Key["results"],Key["learned"],Key["added"],1,Key["source"]}->"invented"] &&
  badCase[{Key["results"],Key["learned"],Key["winner"],Key["clauses"]}->{}] &&
  badCase[{Key["results"],Key["learned"],Key["calls"]}->99],"changed witnesses, proposals and winners"];

check[overview[[All,2]]==={100,10,3,40,41,36,100} &&
  Lookup[totals["solved"],Keys[methods]]==={99,9,3,39,37,33,100} &&
  totals["original_gate"] && !totals["advance"],"closure, short proofs and decision"];
check[orig[[All,4]]==={41,30,13,8,2,0,5},"sources used by the learned proofs"];
check[activate[{overview[[-1,-1]]}]==={"Proof","B007","preimage"} &&
  transfer[cases["B007"],"learned"]==={"tight_random","preimage"} && !proved[cases["B007"],"learned"] &&
  cases["B007"]["results"]["learned"]["closed"] &&
  Head[show["Proof","B007"]]===Column,"B007 closed and compatible with the other proof"];
check[recipeVector[t0,First[library]["recipe"]]==={-1,-2} &&
  Last[trace[t0,winner[unit,"learned"],{0,1,0,1}]]==={0,-131,-23,0} &&
  generate[t0,First[library]["recipe"],visiblePoints[t0]]==={-1,-1,-2,0,0,-6},
  "B001 recipe and proof"];
Print["D2.6 notebook passed both input cells, ",Length[cases]," test machines, all helper obstructions, ",
  Length[methods]," policies, training gains, navigation, provenance, traces and tamper checks."];
End[];Exit[0];
