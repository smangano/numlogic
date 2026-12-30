(* Evaluate the actual notebook from outside the project, without a front end. *)
here=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{here,"D24Evolution.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> here];
workbench=ReleaseHold[Last[cells]];
If[Head[workbench]=!=DynamicModule,Print["Cannot load notebook."];Exit[1]];

Begin["OrbitEvolutionLab`D24Evolution`Private`"];
check[q_,msg_] := If[!TrueQ[q],Print["Failed   ",msg];Exit[1]];
d=D24EvolutionData[];
check[AssociationQ[d] && D24EvolutionData[snapshot]===d &&
  D24EvolutionData[snapshot<>".missing"]===$Failed &&
  Head[D24EvolutionView[snapshot<>".missing"]]===Column,"bundled, local and missing file"];
sheet=d["plan"];records=d["runs"];seedsIn=sheet["seeds"];cap=sheet["budget"];
tasks=AssociationThread[Lookup[sheet["tasks"],"name"],sheet["tasks"]];
names=DeleteDuplicates[Lookup[records,"task"]];hand=references[sheet,names];
check[Keys[hand]===names && references[Append[sheet,"budget"->cap-1],names]===<||>,
  "separate matching hand controls"];
check[digits[{}]==="ε" && digits[{0,0}]==="00" &&
  trace[tasks["Broken phase"],zero,{0,0}]==={{0,0,0,0},{1,0,1,0},{0,2,1,0}} &&
  trace[tasks["Mirror"],hand["Mirror"],{0,1,0}]==={{0,0,0,0},{0,1,1,1},{0,1,1,1},{0,2,2,2}} &&
  truth[hand["Phase"],{0,0,0,0}]==={True,None} && truth[hand["Phase"],{1,0,0,0}]==={True,False} &&
  truth[hand["Doubling"],{0,0,3,0}]==={True,True} && !holds[hand["Doubling"],{0,0,2,0}],
  "finite inputs, simultaneous updates, guards and residues"];
check[Head[wordView[tasks["Mirror"],zero,""]]===Column &&
  Head[wordView[tasks["Plain"],zero,"1+1"]]===Style &&
  Head[wordView[tasks["Phase"],zero,StringRepeat["1",33]]]===Style,"literal bits only"];

sample=SelectFirst[records,First[#["log"]]["status"]==="step" && Length[#["log"]]>1&];
machine=tasks[sample["task"]];ledger=sample["log"];
alter[field_,value_] := !runQ[machine,Append[sample,field->value],cap];
corrupt[where_,value_] := alter["log",ReplacePart[ledger,where->value]];
check[!validQ[Append[d,"runs"->Reverse[records]]] &&
  !validQ[ReplacePart[d,{Key["controls"],-1,Key["word"]}->{1}]] &&
  !validQ[ReplacePart[d,{Key["summary"],Key["guided"],Key["wins"]}->-1]] &&
  alter["archive",{}] && alter["first",-1] &&
  corrupt[{1,Key["step"],Key["after"]},First[ledger]["step"]["before"]] &&
  corrupt[{2,Key["parents"]},{2}] && corrupt[{2,Key["candidate"],Key["clauses"]},{{-1,1,0,0,2,2}}],
  "schedule, word, totals, archive, success time, transition, parent and modulus"];
check[archive[Take[ledger,1]]==={1} && archive[ledger]===sample["archive"] &&
  AllTrue[Range[Length[ledger]],Function[k,Max[archive[Take[ledger,k]]]<=k]],"archive chronology"];

body=FirstCase[workbench,HoldPattern[Dynamic[m_Module,___]]:>HoldComplete[m],$Failed,Infinity];
show[t_,r_,k_,j_] := Block[{target=r["task"],seed=r["seed"],method=r["method"],budget=k,selected=j,tab=t},
  ReleaseHold[body]];
Do[check[Check[Head[show[t,sample,k,k]]===If[t==="Refutations",DynamicModule,Column],False],{k,t}],
  {k,{1,cap}},{t,tabs}];
tableRows[x_] := Rest[FirstCase[x,Grid[g_,___]:>g,$Failed,Infinity]];
pairs=tableRows[show["Pairs",sample,cap,1]];
check[pairs[[All,2]]===(Length[d["summary"][#]["guided_only"]]& /@ Most[Keys[methods]]) &&
  pairs[[All,4]]===(Length[d["summary"][#]["control_only"]]& /@ Most[Keys[methods]]) &&
  AllTrue[pairs,Total[Rest[#]]===Length[names] Length[seedsIn]&],"paired gains, losses and totals"];
Do[check[tableRows[show["Comparison",sample,k,1]][[All,2]]===Table[
  With[{rows=Select[records,#["method"]===m&]},
    fraction[Count[Lookup[rows,"first"],v_Integer/;v<=k],Length[rows]]],{m,Keys[methods]}],{"budget",k}],
  {k,{1,Quotient[cap,2],cap}}];
check[FreeQ[show["Lineage",sample,1,1],"#2"] &&
  Cases[show["Archive",sample,1,1],HoldPattern[Button[Style[label_String,___],___]]:>label,Infinity]==={"#1"},
  "no future links"];

(* Follow buttons as a user would. A budget of one cannot jump forward. *)
pickAction=FirstCase[show["Comparison",sample,1,1],
  HoldPattern[Button[Style["—",___],act_,___]]:>HoldComplete[act],$Failed,Infinity];
archiveAction=FirstCase[show["Archive",sample,cap,cap],
  HoldPattern[Button[Style["#1",___],act_,___]]:>HoldComplete[act],$Failed,Infinity];
check[Block[{target="",seed=-1,method="",selected=cap,budget=1,tab="Comparison"},
    ReleaseHold[pickAction];{target,seed,method,selected,tab}==={sample["task"],First[seedsIn],"enumerate",1,"Lineage"}] &&
  Block[{tab="Archive",selected=cap},ReleaseHold[archiveAction];{selected,tab}==={1,"Lineage"}],
  "follow comparison and archive buttons"];

failed=First[ledger]["step"];
stepBody[p_] := FirstCase[p,HoldPattern[Dynamic[x_stepTable,___]]:>HoldComplete[x],$Failed,Infinity];
actual[x_,source_,bit_] := Block[{src=source,digit=bit},tableRows[ReleaseHold[x]][[All,2;;5]]];
check[actual[stepBody[show["Step test",sample,1,1]],"Failed step",failed["bit"]]===
  {failed["before"],failed["after"]},"step from the log"];
(* Synthetic child tests the two digits against its parent's failed state,
   using the child's own helper regardless of which policy won. *)
child=<|"i"->2,"candidate"->hand["Mirror"],"step"->Null|>;
childStep=stepBody[stepView[machine,child,{First[ledger]}]];
Do[check[actual[childStep,"Parent #1",b]==={failed["before"],next[machine,child["candidate"],failed["before"],b]} &&
  actual[childStep,"Machine start",b]===trace[machine,child["candidate"],{b}],{"switch step and bit",b}],{b,0,1}];
Print["D2.4 workbook passed. Both notebook cells, ",Length[records]," runs, archive, comparison, links and step replay checked."];
End[];Exit[0];
