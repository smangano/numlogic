(* Evaluate the two trusted input cells away from the notebook directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D215Transfer.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D215Transfer`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D215TransferData[reportFile<>".missing"]===$Failed && Head[D215TransferView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
d=D215TransferData[];ts=d["trials"];rs=d["transfer"];c=d["cost"];ss=d["clock_steps"];
check[Length[ts]===33 && Counts[Lookup[ts,"verdict"]]===<|"proved"->5,"open"->28|> &&
  Counts[Lookup[ts,"context"]]===<|"Std"->20,"D214Base"->10,"induction"->3|> &&
  !trialsQ[Most[ts]] && !trialsQ[ReplacePart[ts,1->ts[[2]]]] &&
  !trialsQ[ReplacePart[ts,{1,Key["verdict"]}->"unsupported"]] &&
  !transferQ[ReplacePart[rs,{1,Key["frozen"]}->"open"]] &&
  !stepsQ[Most[ss],rs] && !stepsQ[ReplacePart[ss,{1,Key["uses"]}->{1}],rs] &&
  !reportQ[ReplacePart[d,{Key["cost"],Key["extension"],Key["bytes"]}->1]],
  "schedule, missing and duplicate trials, invalid outcomes and edited cost"];

(* Both checked sources use LF line endings and end with a newline. *)
files=<|"extension"->{"oel","d215clock.py"},"direct"->{"lean","D215Direct.lean"}|>;
Do[With[{b=BinaryReadList[FileNameJoin[Join[{testHere,".."},files[key]]],"Byte"]},
  check[Last[b]===10 && FreeQ[b,13] && Lookup[c[key],{"lines","bytes"}]==={Count[b,10],Length[b]},
    {"source measurement",key}]],{key,Keys[files]}];

check[segment[3,5,2][[-1]]==={5,0,1,2} && segment[3,6,2][[{4,7}]]==={{3,3,2,2},{6,0,2,2}} &&
  segment[1,0,0]==={{0,0,0,0}},"label repetition, valid return, final conflict and zero steps"];
Do[With[{tr=segment[m,k,a]},
  check[Length[tr]===k+1 && First[tr][[2]]===Last[tr][[2]] &&
    tr[[All,3]]===NestList[Mod[#+1,m]&,a,k] &&
    (tr[[All,3]]===tr[[All,4]])===Divisible[k,m] &&
    Check[Head[clockView[m,k,a,ss]]===Column,False],{"clock",m,k,a}]],
  {m,6},{a,0,m-1},{k,0,12}];

(* Exercise the held dynamic views and their callbacks without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,id_:"clock",index_:1,size_:"lines",mod_:3,tick_:6,start_:2] :=
  Block[{tab=which,goal=id,trial=index,unit=size,g=mod,n=tick,p=start},ReleaseHold[body]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",goal="",trial=0},ReleaseHold[act];{tab,goal,trial}];
grids[obj_] := Cases[obj,Grid[grid_,___]:>Rest[grid],Infinity];
Do[check[Check[Head[show[z]]===Column && Head[ToBoxes[show[z],StandardForm]]===TagBox,False],z],{z,tabs}];
check[Sort[Last /@ (click /@ actions[show["Tactics"]])]===Range[33] &&
  Length /@ grids[show["Tactics"]]==={6,3},"stock and guided tables and result links"];
Do[With[{r=ts[[j]],page=show["Tactics","clock",j]},
  check[!FreeQ[page,description[r["goal"]]] && !FreeQ[page,meaning[r["verdict"]]],{"trial",j}]],{j,33}];
check[!FreeQ[trialView[ReplacePart[ts,{1,Key["verdict"]}->"resource"],1,Identity],meaning["resource"]] &&
  !FreeQ[show["Transfer"],meaning["unsupported"]] && FreeQ[show["Transfer","price"],meaning["unsupported"]],
  "resource limit and unsupported statement have distinct explanations"];
Do[With[{acts=click /@ actions[show["Transfer",name]]},
  check[MemberQ[acts,{"Tactics","",trialIndex[ts,{name,"Std","try?"}]}] &&
    MemberQ[acts,{"Clock","",0}] && MemberQ[acts,{"",name,0}],{"navigation",name}]],{name,tasks}];
Do[With[{size=#[u]& /@ Lookup[c,Keys[sourceNames]],page=show["Transfer","clock",1,u]},
  check[Last[grids[page]][[All,2]]===size &&
    Cases[page,Rectangle[{0,0},{w_,1}]:>w,Infinity]==={1,First[size]/Max[size],1,Last[size]/Max[size]},
    {"source bars",u}]],{u,Keys[units]}];
change=FirstCase[Block[{tab="Clock",g=3},ReleaseHold[controls]],HoldPattern[Dynamic[_,act_]]:>HoldComplete[act],$Failed,Infinity];
check[Block[{g=3,p=2},ReleaseHold[change][2];{g,p}]==={2,0} &&
  Length[Last[grids[show["Clock"]]]]===Length[ss] &&
  Length[First[grids[show["Clock","clock",1,"lines",6,12,5]]][[1]]]===14,
  "modulus change keeps the start in range, and maximum return length"];
Print["D2.15 passed both notebook inputs, 33 trials, transfer links, source sizes and 273 clock settings."];
End[];Exit[0];
