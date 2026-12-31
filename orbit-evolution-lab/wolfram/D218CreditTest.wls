(* Exercise the actual notebook from a different directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D218Credit.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D218Credit`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];

(* Evaluate the same counting function both ways, including the empty word. *)
check[And@@Flatten[Table[Last[Last[walk[p,u]]]===Last[pairs[u]][[p+1]],{u,0,255},{p,0,1}]],
  "direct charges and the right fold"];
check[And@@Flatten[Table[heights[u][[p+1]]===SelectFirst[Range[1-p,10,2],Mod[Quotient[u,2^#],2]===0&],
  {u,0,255},{p,0,1}]] && (height /@ Take[values[65],4])==={0,1,6,7},"height including padding"];
check[entryRows[64][[All,5]]===Range[7,2,-1] && Last[entryRows[64]][[2]]===250 &&
  Last[entryRows[3]][[2]]===0 && zCount[0]===0 &&
  And@@Table[zCount[u]===1+IntegerExponent[u,2],{u,1,256}],"entry counts and exceptions"];
check[And@@Table[With[{r=Mod[q,4]},event[8 q+5 r-4]==="V" && event[8 q+7-r]==="W"],
  {q,Select[Range[1,129],MemberQ[{1,2},Mod[#,4]]&]}] && event[1]==="End" &&
  event[65]==="—", "permanent blocks and short endings"];
check[Take[values[65],4]==={65,162,213,238} && (defect /@ Take[values[65],4])==={4,2,0,0} &&
  Take[values[9],5]==={9,22,41,54,9} && Union[defect /@ values[9]]==={1},
  "a zero plateau and a positive plateau"];
Do[With[{xs=values[seed]},check[Mod[xs,4]===Table[1+Mod[n,2],{n,ticks}] &&
  Max[Differences[defect /@ xs]]<=0,{"phase and count",seed}]],{seed,starts}];
check[renders[foldView[65,2,Identity,Identity]] && renders[foldView[1,0,Identity,Identity]] &&
  renders[orbit[9,4,Identity,Identity,Identity,Identity]],"direct display"];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D218CreditData[reportFile<>".missing"]===$Failed && Head[D218CreditView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
d=D218CreditData[];cs=d["cases"];ds=AssociationThread[Lookup[cs,"id"],cs];
check[AllTrue[{"bridge","unused"},status[ds[#]]===plan[ds[#]]==="proved"&] &&
  audit[ds["bridge"]]["dependencies"]===audit[ds["unused"]]["dependencies"] &&
  MemberQ[names[ds["unused"]],"discovery"] && !MemberQ[audit[ds["unused"]]["dependencies"],"discovery"] &&
  machine[ds["phase"]]===40338 && status[ds["phase"]]==="partial" &&
  ds["phase"]["proposal"]["assuming"]==="wait & boundH" &&
  audit[ds["clock"]]["replacements"]["weaken"]==="proved" && initial[ds["clock"]]==="weaken","credit controls"];
check[!caseQ[ReplacePart[ds["bridge"],{Key["result"],Key["audit"],Key["dependencies"]}->{"missing"}]] &&
  !caseQ[ReplacePart[ds["bridge"],{Key["result"],Key["audit"],Key["replacements"]}-><||>]] &&
  !caseQ[ReplacePart[ds["bridge"],{Key["result"],Key["audit"],Key["plan"]}->"none"]] &&
  !caseQ[ReplacePart[ds["bridge"],{Key["proposal"],Key["proof"]}->{}]] &&
  !caseQ[ReplacePart[ds["bridge"],{Key["result"],Key["trace"],1,Key["uses"]}->{"accepted"}]],
  "changed dependency, replacement, plan, program and forward reference"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,key_:"unused",item_:"discovery",m_:"Lean",v_:65,t_:2,part_:body,block_:"V"] :=
  Block[{tab=which,id=key,sel=item,mode=m,x=v,j=t,start=v,seed=v,letter=block},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",id="",sel="",j=-1},ReleaseHold[act];{tab,id,sel,j}];
Do[check[renders[show[z]] && Check[Head[ToBoxes[show[z,"unused","discovery","Lean",65,2,controls],StandardForm]]=!=Symbol,False],z],{z,tabs}];
opens=click /@ actions[show["Results"]];
Do[With[{k=c["id"]},
  check[MemberQ[opens,{"Proof",k,initial[c],-1}],{"open proof",k}];
  Do[With[{id0=a["name"]},
    check[MemberQ[Last[window[trace[c],id0]],a],{"selected declaration visible",k,id0}];
    check[And@@Table[renders[show["Proof",k,id0,m]],{m,{"Lean","Proposal"}}],{"declaration",k,id0}];
    With[{dest=click /@ actions[show["Proof",k,id0]]},
      Do[check[MemberQ[dest,{"","",ref,-1}],{"direct link",k,id0,ref}],{ref,a["uses"]}]]],{a,trace[c]}]],{c,cs}];
Do[check[renders[show["Entry","unused","discovery","Lean",s]],{"entry",s}],{s,entryStarts}];
Do[check[MemberQ[click /@ actions[show["Entry"]],{"Proof","phase",z,-1}] &&
  MemberQ[names[ds["phase"]],z],{"entry link",z}],{z,{"zCount","entryEven","entry"}}];
go=click /@ actions[show["40338"]];
check[MemberQ[opens,{"40338","","",-1}] && MemberQ[go,{"Bit fold","","",-1}] &&
  MemberQ[go,{"Proof","phase","height",-1}] && MemberQ[go,{"Proof","phase","event",-1}] &&
  MemberQ[click /@ actions[show["Bit fold"]],{"Proof","phase","dRead",-1}] &&
  SubsetQ[names[ds["phase"]],{"height","dRead","event"}] && MemberQ[go,{"Proof","phase",initial[ds["phase"]],-1}] && MemberQ[go,{"","","",7}] &&
  MemberQ[click /@ actions[show["Bit fold"]],{"40338","","",-1}],"orbit navigation"];
Do[check[renders[show["Bit fold","unused","discovery","Lean",seed,t]] &&
  renders[show["40338","unused","discovery","Lean",seed,t]],{"fold and orbit",seed,t}],
  {seed,starts},{t,ticks}];
Do[With[{br=blockRows[l,y],panel0=show["Blocks","phase","pending","Lean",y,2,body,l]},
  check[renders[panel0] && And@@Map[#[[2]]===#[[3]] && #[[5]]-#[[4]]===Boole[l==="V"] &&
    (l==="V" || #[[7]]-#[[6]]===3)&,br],{"blocks",l,y}];
  With[{dest=click /@ actions[panel0]},
    check[Length[dest]>=4 && AllTrue[dest,Take[#,2]==={"Proof","phase"} && MemberQ[names[ds["phase"]],#[[3]]]&],
      {"block links",l,y}]]],{l,{"V","W"}},{y,{1,2,5,6,9,22,65}}];
Print["D2.18 passed the notebook inputs, proof audits, navigation, 1,024 defect and height checks, 88 interactive orbit settings and 14 block comparisons."];
End[];Exit[0];
