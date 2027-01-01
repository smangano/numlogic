(* Evaluate the two trusted notebook inputs against only the checked-in
   rehearsal. Construct incomplete and interrupted reports in memory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"ModelPilot.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`ModelPilot`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{obj=q},Head[obj]===Column && Head[ToBoxes[obj,StandardForm]]===TagBox],False];
data=ModelPilotData[];
check[AssociationQ[data] && Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,
  "bundled manifest, rehearsal and notebook inputs"];
m0=data["manifest"];fake=data["example"];
check[manifestQ[m0] && reportQ[fake,"fake"] && !reportQ[fake,"live"] &&
  m0["transport"]["timeoutSeconds"]===900 && !manifestQ[ReplacePart[m0,{"transport","timeoutSeconds"}->180]] &&
  !manifestQ[ReplacePart[m0,"table"->1]] && !manifestQ[ReplacePart[m0,{"transport","maxRetries"}->1]] &&
  !manifestQ[ReplacePart[m0,{"transport","cache"}->"automatic"]] &&
  !manifestQ[ReplacePart[m0,{"finder","firstOutput"}->8000]],"frozen pilot only"];
check[read[FileNameJoin[{folder,"pilot.json"}],"wrong"]===$Failed &&
  renders[panel[$Failed]] && renders[body[$Failed,m0,"Overview",1]],
  "missing local reports and rejected digests"];
Do[check[!TrueQ[Quiet@reportQ[ReplacePart[fake,bad],"fake"]],{"reject",bad}],{bad,{
   "manifestSHA256"->StringRepeat["x",64],"version"->2,"mode"->"live","status"->"unexpected",
   "proofs"->9,"limitMicros"->1,"availableMicros"->1,{"totals","chargedMicros"}->0,
   {"totals","cachedTokens"}->Null,{"totals","heldMicros"}->1,{"attempts",1,"pair"}->2,
   {"attempts",2,"arm"}->"other",{"attempts",3,"calls"}->7,{"attempts",2,"status"}->"partial",
   {"attempts",1,"inputTokens"}->-1,{"attempts",1,"ruleTurn"}->5,{"attempts",1,"finderTurn"}->3,
   {"attempts",1,"credit"}->False,{"attempts",1,"reasoningTokens"}->32001,
   {"rule","repairSuccesses"}->9,{"finder","turns",2,"successes"}->0}}];
check[!reportQ[Append[fake,"raw"->"unused"],"fake"] &&
  !reportQ[ReplacePart[fake,{"attempts",1}->Append[First[fake["attempts"]],"source"->"unused"]],"fake"],
  "unrecognized fields"];
check[fake["proofs"]===8 && fake["totals"]["calls"]===32 &&
  fake["rule"]["repairSuccesses"]===8 && fake["finder"]["repairSuccesses"]===8,
  "scripted rejections and recoveries"];

(* A real report can have a missing cache breakdown, no attempted slots,
   or an outstanding dispatch with no receipt. Never read a user's file. *)
zeroStage[n_] := <|"turns"->Table[<|"turn"->i,"calls"->0,"successes"->0|>,{i,n}],
  "repairAttempts"->0,"repairSuccesses"->0|>;
empty=Join[fake,<|"mode"->"live","status"->"halted","availableMicros"->3584000,
   "attempts"->{},"proofs"->0,"rule"->zeroStage[4],"finder"->zeroStage[2],
   "totals"->AssociationMap[0&,Keys[fake["totals"]]]|>];
held=Join[empty["totals"],<|"calls"->1,"unknownCalls"->1,"cachedTokens"->Null,"heldMicros"->144000|>];
interrupted=ReplacePart[empty,{"status"->"running","availableMicros"->3440000,
  "totals"->held,{"rule","turns",1,"calls"}->1,"attempts"->{
  Join[held,<|"pair"->1,"arm"->"feedback","credit"->False,"status"->"partial","ruleTurn"->0,"finderTurn"->0|>]} }];
halted=Append[interrupted,"status"->"halted"];
check[reportQ[empty,"live"] && reportQ[interrupted,"live"] && reportQ[halted,"live"] &&
  !reportQ[Append[interrupted,"status"->"completed"],"live"],"incomplete local reports"];
receipt=<|"httpStatus"->429,"error"-><|"code"->"unused"|>|>;
check[!reportQ[Append[empty,"reason"->"preflight HTTP 429"],"live"] &&
  !reportQ[Append[halted,"httpStatus"->429],"live"] &&
  !reportQ[ReplacePart[halted,{"attempts",1}->Append[First[halted["attempts"]],"receipt"->receipt]],"live"],
  "private refusal details must stay out of summaries"];
check[FreeQ[viewer,_Button] && FreeQ[viewer,_RunProcess] && FreeQ[viewer,_URLRead],"no launch controls"];
handler=FirstCase[viewer,HoldPattern[SetterBar[Dynamic[_,fn_],{"fake"->_,"live"->_}]]:>HoldComplete[fn],$Failed,Infinity];
check[handler=!=$Failed && Block[{mode="fake",local=empty,
  localFile=FileNameJoin[{folder,"pilot-rehearsal.json"}]},
  ReleaseHold[handler]["live"];mode==="live" && local===$Failed &&
    (ReleaseHold[handler]["fake"];mode==="fake")],
  "selecting a mislabeled export fails closed and rehearsal remains available"];
content=FirstCase[viewer,HoldPattern[Dynamic[z_body,TrackedSymbols:>{_,_,_,_,_,_}]]:>HoldComplete[z],$Failed,Infinity];
check[content=!=$Failed,"interactive review body"];
show[r_,t_,i_:1] := Block[{mode=r["mode"],m=m0,f=fake,local=r,tab=t,p=i},ReleaseHold[content]];
Do[Do[check[renders[show[r,t]],{r["status"],t}],{t,tabs}];
   Do[check[renders[show[r,"Pair detail",i]],{r["status"],"pair",i}],{i,4}],
   {r,{fake,interrupted,halted,empty}}];
settings=show[fake,"Manifest"];
illustration=FirstCase[settings,HoldPattern[Dynamic[z_draftTable,TrackedSymbols:>{speed}]]:>HoldComplete[z],$Failed,Infinity];
check[!FreeQ[settings,Row[{900," s"}]] && illustration=!=$Failed,"socket timeout and draft illustration"];
Do[Block[{speed=s},With[{grid=ReleaseHold[illustration]},
  check[Head[grid]===Grid && Cases[grid,Row[{n_Integer," s"}]:>n,Infinity]===Ceiling[{12000,23500,4000,7500}/s],
    {"draft and repair seconds at assumed rate",s}]]],{s,{10,20,40,72,80}}];
amounts[r_] := Cases[show[r,"Overview"],Style[s_String,___]/;StringStartsQ[s,"$"]:>s,Infinity];
check[amounts[empty]==={"$0.000000","$0.000000","$3.584000","$3.584000"} &&
  amounts[halted]==={"$0.000000","$0.144000","$3.440000","$3.584000"},
  "no generation reservation at preflight and full hold after dispatch"];
check[Length[Cases[show[fake,"Repair rates"],_Graphics,Infinity]]===6 &&
  !FreeQ[show[interrupted,"Overview"],"$0.144000"] && !FreeQ[show[empty,"Repair rates"],"No trials"] &&
  !FreeQ[show[fake,"Manifest"],manifestSHA],"per-turn bars, unresolved hold, zero denominators and digest"];
Print["Model pilot passed both notebook inputs, manifest and rehearsal checks, four tabs, four pairs, draft timing, private field rejection, incomplete runs and unresolved holds."];
End[];
Exit[0];
