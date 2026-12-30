(* Evaluate the two trusted input cells away from the notebook directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D214Rediscovery.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D214Rediscovery`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D214RediscoveryData[reportFile<>".missing"]===$Failed && Head[D214RediscoveryView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
data=D214RediscoveryData[];
cs=data["cases"];s=data["search"];fs=s["folds"];ts=s["timing"];rs=s["relations"];ss=s["steps"];
check[Length[fs]===60 && Count[Lookup[fs,"counterexample"],Null]===1 &&
  Length[ts]===12 && Count[Lookup[ts,{"alignment","collision"}],{Null,Null}]===1 &&
  Lookup[rs,"permitted"]==={16,10,10,4,6} && Lookup[s["ablations"],"proved"]===ConstantArray[False,8] &&
  s["facts"]===16 && Length[ss]===11 && Last[ss]["uses"]==={2,10},"screen, dependency count and removals"];
check[time["i%g",3,0]===3 && !timeWitnessQ[Append[First[ts],"alignment"-><|"i"->0,"g"->1|>],"alignment"] &&
  !foldWitnessQ[Append[First[fs],"counterexample"->Null]] &&
  !foldWitnessQ[Append[Last[fs],"counterexample"-><|"x"->1,"fee"->1,"tail"->0|>]] &&
  !relationQ[Append[First[rs],"permitted"->15]] && !stepsQ[ReplacePart[ss,{11,Key["uses"],1}->11]],
  "Lean remainder at zero and invalid witnesses, counts or dependencies"];
check[!reportQ[ReplacePart[data,{Key["cases"],2,Key["reader"],Key["pay"],1}->0]] &&
  !reportQ[ReplacePart[data,{Key["cases"],1,Key["rows"],1}->{0,0}]] &&
  !reportQ[ReplacePart[data,{Key["search"],Key["steps"],3,Key["fact"]}->"Different claim"]] &&
  !reportQ[ReplacePart[data,Key["cases"]->Reverse[cs]]],"altered readers, scanner rows, proof and roster"];
check[Take[orbit[cs[[1]],68],2]==={{0,68,15},{1,102,12}} &&
  Take[orbit[cs[[2]],4],5]==={{0,4,4},{1,6,6},{2,9,4},{3,14,6},{4,9,4}} &&
  samples[orbit[cs[[2]],4],2][[All,3]]===ConstantArray[4,7],"growth, one-tick rise and sampled repetition"];
Do[With[{tr=orbit[c,x],g=c["gap"]},
  check[AllTrue[tr,#[[2]]<2^#[[3]]&] && Max[Drop[tr[[All,3]],g]-Drop[tr[[All,3]],-g]]<=0,
    {c["code"],x}]],{c,cs},{x,Join[Range[0,63],{68,256,2^256-1}]}];

(* Exercise the dynamic panes and their held callbacks without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,id_:315,x_:"4",j_:0,n_:11] :=
  Block[{tab=which,code=id,seed=x,k=j,fold=55,trial={11,"collision"},step=n},ReleaseHold[body]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=0,seed="",k=-1,fold=0,trial=None,step=0},
  ReleaseHold[act];{tab,code,seed,k,fold,trial,step}];
grids[obj_] := Cases[obj,Grid[grid_,___]:>Rest[grid],Infinity];
Do[check[Check[Head[show[z]]===Column && Head[ToBoxes[show[z],StandardForm]]===TagBox,False],z],{z,tabs}];
setters=Cases[Block[{tab="Examples"},ReleaseHold[controls]],HoldPattern[Dynamic[_,act_]]:>HoldComplete[act],Infinity];
setValue[j_,v_] := Block[{seed="4",code=315,k=3},ReleaseHold[setters[[j]]][v];{code,seed,k}];
check[setValue[1,23649]==={23649,"68",0} && setValue[2,"9"]==={315,"9",0} &&
  setValue[3,"0"]==={315,"0",0} &&
  MemberQ[click /@ actions[show["Overview"]],{"Examples",315,"4",0,0,None,0}] &&
  MemberQ[click /@ actions[show["Overview"]],{"Examples",23649,"68",0,0,None,0}] &&
  First[click[First[actions[show["Comparison"]]]]]==="Proof","navigation to examples and proof"];
check[Sort[(click /@ actions[show["Bit price"]])[[All,5]]]===Range[60] &&
  Sort[(click /@ actions[show["Sampling"]])[[All,6]]]===Sort[Tuples[{Range[12],{"collision","alignment"}}]] &&
  AllTrue[fs,Check[Head[foldCard[#]]===Column,False]&] &&
  AllTrue[ts,Check[Head[timeCard[#,"collision"]]===Column && Head[timeCard[#,"alignment"]]===Column,False]&],
  "every candidate and rejection control"];
Do[With[{gs=grids[show["Proof",315,"4",0,j]]},
  check[Length[First[gs]]===11 && (Last /@ (click /@ actions[gs[[1,j,3]]]))===ss[[j]]["uses"] &&
    (ss[[j]]["uses"]==={} || (Last /@ (click /@ actions[gs[[2]]]))===ss[[j]]["uses"]),
    {"proof links",j}]],{j,11}];
check[Head[show["Examples",315,"1+2"]]===Framed && Head[show["Examples",315,IntegerString[2^256]]]===Framed &&
  Length[grids[show["Examples",23649,"0"]][[2]]]===2 &&
  Length[grids[show["Examples",315,IntegerString[2^256-1]]][[2]]]===258 &&
  (click /@ actions[show["Examples"]])[[All,4]]===Range[horizon] &&
  Cases[show["Examples"],Line[pts_]:>Length[pts],Infinity]==={13,7} &&
  Cases[show["Examples",23649,"68",12],Line[pts_]:>Length[pts],Infinity]==={13,13},
  "input limits, empty and long words, tick controls and plot sampling"];
Print["D2.14 passed both notebook inputs, 60 bound tests, 12 sampling rules, five comparisons, 11 proof steps and both examples."];
End[];Exit[0];
