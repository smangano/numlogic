(* Run from any working directory. Use only the two trusted notebook cells. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D25Houdini.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];

Begin["OrbitEvolutionLab`D25Houdini`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && D25HoudiniData[reportFile<>".missing"]===$Failed &&
  Head[D25HoudiniView[reportFile<>".missing"]]===Column,"notebook cells and missing data"];
data=D25HoudiniData[];
cases=AssociationThread[machineID /@ data["test"],data["test"]];
results=AssociationThread[Lookup[data["results"],"task"],data["results"]];
check[Length[results]===360 && Length[visible["atoms"]]===528 && Length[atoms]===1650 &&
  Lookup[summary[data["results"]],{"visible_closed","visible_short","banks","eliminations"}]==={357,348,384,3260},
  "all elimination traces and totals"];
(* Verify the vectorized guard, inequality and residue arithmetic directly. *)
Do[check[fail[p,x]===(Boole[test[#,x]===False]& /@ p["atoms"]),{"atoms",x}],
  {p,{visible,extended}},{x,{{0,1,2,0},{1,-4,7,-1},{0,2,-3,1},{1,-8,-5,-8}}}];
item=results["M1360"];choices=item["banks"];t0=cases["M1360"]["task"];
walks=walk[t0,#]& /@ choices;
lastEvent=Last[walks[[1]]["events"]];
check[Lookup[choices,"surviving"]==={0,422,439} && lastEvent["before"]==={1,1,2,0} &&
  lastEvent["bit"]===0 && lastEvent["after"]==={1,1,0,0} && MemberQ[lastEvent["lost"],targetAtom] &&
  Last[OrbitEvolutionLab`D24Evolution`Private`trace[t0,item["winner"],{0,1,0,1}]]==={0,22,43,0},
  "M1360 walkthrough"];
check[First[results["M1300"]["banks"]]["surviving"]===135 &&
  First[results["M1441"]["banks"]]["surviving"]===132,"other examples"];
badCase[q_] := !TrueQ[caseQ[cases["M1360"],q]];
check[badCase[ReplacePart[item,{Key["banks"],1,Key["steps"],8}->{0,2,3,0,0}]] &&
  badCase[ReplacePart[item,{Key["banks"],2,Key["live_id"]}->""]] &&
  badCase[ReplacePart[item,{Key["banks"],1,Key["closed"]}->True]] &&
  badCase[ReplacePart[item,{Key["winner"],Key["clauses"]}->{}]],"edited steps, digests, flags and proofs"];

(* Follow the same callbacks that the front end triggers. *)
body=FirstCase[viewer,HoldPattern[Dynamic[m_Module,___]]:>HoldComplete[m],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,name_,part_:body] := Block[{target=name,tab=which,k=cases[name]["size"]},ReleaseHold[part]];
grids[x_] := Cases[x,Grid[g_,___]:>Rest[g],Infinity];
Do[check[Check[Head[show[z,id]]===Column,False],{z,id}],{z,tabs},{id,{"M0002","M1360","M1441"}}];
overview=grids[show["Coverage","M1441"]];
check[overview[[1,All,2;;4]]==={{48,1,0},{53,11,0},{53,8,0},{56,6,0},{59,7,0},{55,6,0},{90,13,0},{120,120,120}} &&
  overview[[2,All,2]]==={348,9,3},"machine counts by policy and proof size"];
activate[x_] := With[{held=FirstCase[x,HoldPattern[Button[_,action_,___]]:>HoldComplete[action],$Failed,Infinity]},
  Block[{tab="",target="",k=0},ReleaseHold[held];{tab,target,k}]];
check[activate[{overview[[2,2,3]]}]==={"Short proof","M1300",2} &&
  activate[{overview[[2,3,3]]}]==={"Elimination","M1305",2},"coverage jumps"];
go=FirstCase[show["Elimination","M1360",controls],
  HoldPattern[InputField[Dynamic[_,f_],String,___]]:>f,$Failed,Infinity];
check[Block[{target="",k=1},go["m1441"];go["m0001"];go["unknown"];{target,k}]==={"M1441",3},
  "valid held-out machine ID"];
attempt=FirstCase[show["Elimination","M1360"],HoldPattern[Dynamic[a_With,___]]:>HoldComplete[a],$Failed,Infinity];
inspect[a_,n_] := Block[{i=a,j=n},With[{out=ReleaseHold[attempt]},
  ReleaseHold[FirstCase[out,HoldPattern[Dynamic[col_Column,___]]:>HoldComplete[col],$Failed,Infinity]]]];
Do[check[Check[!FreeQ[inspect[a,n],_Graphics],False],{"attempt",a,n}],
  {a,3},{n,{1,Length[choices[[a]]["steps"]]}}];
check[!FreeQ[inspect[1,8],"L ≤ R    (goal)"],"last step removes the goal"];
word=FirstCase[show["Word trace","M1360"],HoldPattern[Dynamic[a_With,___]]:>HoldComplete[a],$Failed,Infinity];
check[Block[{choice=1,bits="0101"},Head[ReleaseHold[word]]===Column] &&
  Head[wordView[t0,item["winner"],"01+1"]]===Style,"trace view and literal bits"];
extras=Keys[Select[results,AssociationQ[#["alternative"]]&]];
check[Length[extras]===9 && summary[data["results"]]["alternatives"]===<|"3"->6,"4"->3|> &&
  Length[results["M1300"]["alternative"]["winner"]["clauses"]]===3 &&
  Length[results["M1321"]["alternative"]["winner"]["clauses"]]===4,
  "no-helper alternatives and clause counts"];
Do[
  extra=results[id]["alternative"]["winner"];
  check[!FreeQ[show["Short proof",id],"Without H"] && !FreeQ[show["Short proof",id],formula[First[extra["clauses"]]]],
    {"alternative proof",id}];
  word=FirstCase[show["Word trace",id],HoldPattern[Dynamic[a_With,___]]:>HoldComplete[a],$Failed,Infinity];
  check[Block[{choice=3,bits="0101"},With[{view=ReleaseHold[word]},
    !FreeQ[view,formula[First[extra["clauses"]]]] && Last[grids[view][[1]]][[6]]===0]],
    {"trace without H",id}],{id,extras}];
check[!caseQ[cases["M1300"],Append[results["M1300"],"alternative"->Null]],"missing alternative"];
Print["D2.5c notebook passed both cells, all ",Length[results],
  " machines, elimination witnesses, coverage, navigation and traces."];
End[];Exit[0];
