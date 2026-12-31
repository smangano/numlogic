(* Evaluate only the two trusted notebook inputs, from another directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D216Gate.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D216Gate`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D216GateData[reportFile<>".missing"]===$Failed && Head[D216GateView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
d=D216GateData[];cs=d["cases"];ds=AssociationThread[Lookup[cs,"id"],cs];
expected=<|"half"->"proved","ordered"->"proved","conflict"->"miss","memory"->"proved",
  "strict"->"proved","direct"->"proved","weak"->"rejected","either"->"rejected","swap"->"rejected",
  "opposite"->"rejected","change"->"rejected","free"->"unsupported","limit"->"unsupported"|>;
check[Sort[Keys[ds]]===Sort[Keys[expected]] && AllTrue[cs,resultOf[#]===expected[#["id"]]&] &&
  Sort[Keys[interpretation]]===Sort[Keys[expected]],"all public controls and verdicts"];
compared=Lookup[ds,{"direct","swap","opposite"}];
check[SameQ@@Lookup[compared,"proposal"] && SameQ@@Lookup[Lookup[compared,"result"],"proposal_sha256"] &&
  DuplicateFreeQ[Lookup[Lookup[compared,"result"],"target_sha256"]] &&
  goalOf /@ compared==={"escape","escape","cycles"} && Lookup[compared,"code"]==={21566,7998,21566} &&
  Last[ds["either"]["proposal"]["term"]]===ds["direct"]["proposal"]["term"],"one term, changed tasks and OR wrapper"];
check[!reportQ[ReplacePart[d,{Key["cases"],1,Key["result"],Key["status"]}->"miss"]] &&
  !caseQ[ReplacePart[ds["half"],{Key["task"],Key["rows"],1}->{1,1}]] &&
  !caseQ[ReplacePart[ds["direct"],{Key["proposal"],Key["term"]}->"untrusted"]] &&
  !caseQ[ReplacePart[ds["conflict"],{Key["result"],Key["trace"],1,Key["witness"],Key["y"]}->1]] &&
  !caseQ[ReplacePart[ds["strict"],{Key["result"],Key["args"],Key["credits"],1}->1]],
  "altered verdict, table, proof data, price obstruction or credit"];
check[orbit[decode[21566],0]===Range[0,12] && repeat[orbit[decode[21566],0]]===None &&
  repeat[orbit[decode[315],4]]==={2,4} && repeat[orbit[decode[7998],4]]==={3,4} &&
  creditQ[decode[21566],{2,1,0}] && !creditQ[decode[21566],{2,0,0}] &&
  (price[ds["memory"]["result"]["args"],#]& /@ Take[orbit[decode[315],4],3])==={4,6,4},
  "known successor, repeated values, local increase test and two-tick pricing"];

(* Exercise the dynamic panes and held callbacks without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,c_:First[cs],f_:"all",j_:1,s_:"4",q_:"either",part_:body] :=
  Block[{tab=which,id=c["id"],filter=f,sel=j,seed=s,choice=q,b=4},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",id="",sel=0,seed="",choice=""},ReleaseHold[act];{tab,id,sel,seed,choice}];
grids[obj_] := Cases[obj,Grid[grid_,___]:>Rest[grid],Infinity];
Do[check[Check[Head[show[z]]===Column && Head[ToBoxes[show[z],StandardForm]]===TagBox,False],z],{z,tabs}];
Do[check[Length[First[grids[show["Controls",First[cs],v]]]]===Count[Values[expected],v],{"filter",v}],{v,Keys[outcomes]}];
opens=click /@ actions[show["Controls"]];
Do[With[{page=show["Submission",c],key=c["id"],start=defaultSeed[c]},
  check[MemberQ[opens,{"Submission",key,1,start,""}] && !FreeQ[page,interpretation[key]] &&
    MemberQ[click /@ actions[page],{"Claims","",0,"",goalOf[c]}] &&
    MemberQ[click /@ actions[page],{"Orbit","",0,start,""}] &&
    Check[Head[ToBoxes[page,StandardForm]]===TagBox && Head[show["Orbit",c]]===Column,False] &&
    Rest[First[scannerTable[c["task"]]]][[All,1]]==={0,0,1,1,2,2},{"submission",key}]],{c,cs}];
check[MemberQ[click /@ actions[show["Submission",ds["either"]]],{"Claims","",0,"","either"}] &&
  MemberQ[click /@ actions[show["Submission",ds["direct"]]],{"Submission","opposite",1,"4",""}] &&
  MemberQ[click /@ actions[show["Submission",ds["conflict"]]],{"Orbit","",0,"1",""}] &&
  AllTrue[Keys[goals],!FreeQ[claimView[#],formula[#]]&],"same term across tasks, quantifiers and witness links"];
check[Head[show["Orbit",ds["strict"],"all",1,"1+1"]]===Framed &&
  Head[show["Orbit",ds["half"],"all",1,IntegerString[2^256]]]===Framed &&
  Length[First[grids[show["Orbit",ds["half"],"all",1,IntegerString[2^256-1]]]]]===13,
  "input validation and 256-bit starting value"];
Print["D2.16 passed both notebook inputs, 13 verdicts, task comparisons, price and credit checks, traces and navigation."];
End[];Exit[0];
