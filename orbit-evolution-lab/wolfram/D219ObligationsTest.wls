(* Load the actual notebook inputs, with the kernel in another directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D219Obligations.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D219Obligations`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D219ObligationsData[reportFile<>".missing"]===$Failed &&
  Head[D219ObligationsView[reportFile<>".missing"]]===Column,"notebook and missing report"];
d=D219ObligationsData[];cs=d["cases"];ds=AssociationThread[Lookup[cs,"id"],cs];
check[reportQ[d] && AllTrue[cs,caseQ] && solved[ds["idle"]] && solved[ds["half"]] &&
  AllTrue[{"assume","void","phase","width"},!solved[ds[#]]&] &&
  status[ds["half"]]==="partial" && Length[answers[ds["half"]]]===2 &&
  shortcut[ds["assume"]]==="direct" && shortcut[ds["void"]]==="contradiction","statuses and answers"];
check[!caseQ[ReplacePart[ds["assume"],{Key["result"],Key["coverage"]}->True]] &&
  !caseQ[ReplacePart[ds["idle"],{Key["result"],Key["deletions"],1,Key["status"]}->"proved"]] &&
  !caseQ[ReplacePart[ds["phase"],{Key["proposal"],Key["proof"]}->{}]] &&
  !caseQ[ReplacePart[ds["half"],{Key["answers"],1,Key["id"]}->"wrong"]] &&
  !caseQ[ReplacePart[ds["half"],{Key["answers"],1,Key["proposal"],Key["proof"]}->{}]] &&
  !caseQ[ReplacePart[ds["half"],{Key["result"],Key["obligations"],1,Key["status"]}->"open"]] &&
  !reportQ[ReplacePart[d,{Key["width_control"],Key["phased"]}->"miss"]],"invalid report links"];
check[MemberQ[audit[ds["idle"]]["dependencies"],"discovery"] &&
  audit[ds["idle"]]["replacements"]["discovery"]==="miss" &&
  SelectFirst[deletions[ds["idle"]],#["name"]==="discovery"&]["status"]==="survives" &&
  Length[deletions[ds["phase"]]]===Length[deletions[ds["width"]]]===74,"deletion cases"];
(* Independent direct formulae for the stopping rule and the changed fold.
   At u=0 there is no actual digit, even though IntegerDigits[0,2] is {0}. *)
Do[With[{len=If[u===0,0,IntegerLength[u,2]],x=4u+2-phase},
  check[measure[u,phase,True]===SelectFirst[Range[1-phase,12,2],Mod[Quotient[u,2^#],2]===0&] &&
    measure[u,phase,False]===len+1-Mod[phase+len,2] &&
    x<4*2^measure[u,phase,False],{"fold",u,phase}]],{phase,0,1},{u,0,1023}];
check[measure[2,1,True]===0 && 9>=4*2^measure[2,1,True] && 9<4*2^measure[2,1,False] &&
  family[4,1]==={65,16,5,0,6} && family[4,0]==={66,16,5,1,5},"width control and padding"];

(* Exercise the functions inside the notebook's Dynamic objects and execute
   each kind of navigation button against lexically isolated state. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,id_:"idle",item_:"discovery",fmt_:"Mentions",slot_:1,when_:"With answers",power_:4,phase_:1,part_:body] :=
  Block[{tab=which,key=id,caseID=id,sel=item,mode=fmt,idx=slot,stage=when,n=power,k=phase},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",key="",sel="",caseID="",idx=0,stage=""},ReleaseHold[act];{tab,key,sel,caseID,idx,stage}];
links[obj_] := click /@ actions[obj];
Do[check[renders[show[z]] && Check[Head[ToBoxes[show[z,"half","cap","Lemma",1,"With answers",4,1,controls],StandardForm]]=!=Symbol,False],z],{z,tabs}];
start=links[show["Results"]];
check[MemberQ[start,{"Deletion","idle","discovery","",0,""}] &&
  MemberQ[start,{"Obligations","","","half",1,"Before answers"}] &&
  MemberQ[start,{"Two heights","","","",0,""}] &&
  !FreeQ[show["Deletion"],_String?(StringContainsQ[#,"u_idle"]&)],"overview links and idle line"];
Do[With[{id=c["id"],xs=deletions[c]},
  If[xs=!={},check[MemberQ[start,{"Deletion",id,initial[c],"",0,""}],{"overview opens",id}]];
  Do[With[{key0=t["name"]},check[MemberQ[Last[window[xs,key0]],t] &&
    AllTrue[{"Lemma","Mentions","Proposal"},renders[show["Deletion",id,key0,#]]&],{"lemma",id,key0}]],{t,xs}];
  Do[check[renders[show["Obligations",id,"","",q]],{"claim",id,q}],{q,Length[debts[c]]}]],{c,cs}];
check[MemberQ[links[show["Deletion","idle"]],{"","","bounded","",0,""}] &&
  MemberQ[links[show["Deletion","phase","shrink"]],{"Obligations","","","phase",1,"With answers"}] &&
  MemberQ[links[show["Obligations","phase","","",2]],{"","","","width",0,""}] &&
  MemberQ[links[show["Obligations","half"]],{"","","","",2,""}] &&
  MemberQ[links[show["Obligations","width","","",2]],{"Two heights","","","",0,""}],"within and between cases"];
Do[check[renders[show["Obligations","half","","",q,"Before answers"]] &&
  FreeQ[show["Obligations","half","","",q,"Before answers"],"Checked answer"] &&
  !FreeQ[show["Obligations","half","","",q,"With answers"],"Checked answer"],{"answer switch",q}],{q,2}];
Do[With[{obj=show["Two heights","phase","","",1,"With answers",power,phase]},
  check[renders[obj] && family[power,phase][[4]]===1-phase &&
    AllTrue[{"phase","width"},MemberQ[links[obj],{"Obligations","","",#,2,"With answers"}]&],
    {"height links",power,phase}]],{phase,0,1},{power,powers}];
Print["D2.19 passed notebook inputs, report checks, all deletion views, obligation links, 4,096 fold checks and 22 height comparisons."];
End[];Exit[0];
