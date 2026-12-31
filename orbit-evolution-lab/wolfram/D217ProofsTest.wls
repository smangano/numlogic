(* Evaluate only the two trusted notebook inputs, from another directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D217Proofs.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D217Proofs`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D217ProofsData[reportFile<>".missing"]===$Failed && Head[D217ProofsView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
d=D217ProofsData[];cs=d["cases"];ds=AssociationThread[Lookup[cs,"id"],cs];
expected=<|"clock"->"proved","broken"->"rejected","missing"->"rejected","half"->"proved",
  "escape"->"proved","swap"->"rejected","sketch"->"proved","short"->"miss","bridge"->"proved","stride"->"rejected"|>;
check[Sort[Keys[ds]]===Sort[Keys[expected]] && AllTrue[cs,status[#]===expected[#["id"]]&],"all verdicts"];
check[First[failure[ds["broken"]]]==="phase" && trace[ds["broken"]][[initial[ds["broken"]]]]["name"]==="phase" &&
  ds["swap"]["proposal"]===ds["escape"]["proposal"] && ds["swap"]["task"]=!=ds["escape"]["task"] &&
  AllTrue[comparePairs,difference@@(input /@ Lookup[ds,#])=!=None&],"changed inputs and failing line"];
check[!proofQ[ReplacePart[ds["clock"],{Key["result"],Key["trace"],1,Key["uses"]}->{"accepted"}]] &&
  !caseQ[ReplacePart[ds["half"],{Key["proposal"],Key["proof"]}->{}]] &&
  !planQ[ReplacePart[ds["sketch"],{Key["result"],Key["trace"],1,Key["trials"],4,Key["witness"],Key["x"]}->0]] &&
  !planQ[ReplacePart[ds["short"],{Key["result"],Key["trace"],1,Key["trials"],1,Key["fill"]}->{4,4,4}]],
  "forward reference, altered proposal, witness and fill"];
check[And@@Flatten[Table[With[{tr=segment[g,p,n]},
    (Last[tr][[3]]===Last[tr][[4]])===Divisible[n,g] &&
    And@@(#[[3]]===#[[4]]& /@ Most[tr])],{g,2,6},{p,0,g-1},{n,0,12}]],
  "every dial, starting label and return tick"];
trials=First[trace[ds["sketch"]]]["trials"];
check[Most[trials]===First[trace[ds["short"]]]["trials"] && Length[trials]===6 &&
  trials[[4]]["witness"]===<|"x"->16,"y"->36|> && Last[trials]["fill"]==={0,1,0},
  "five attempts, obstruction and successful sixth completion"];
cap[c_] := SelectFirst[c["proposal"]["lemmas"],#["name"]==="cap"&];
check[AssociationQ[cap[ds["half"]]] && cap[ds["half"]]===cap[ds["bridge"]] &&
  Take[bridgeRows[ds["bridge"],4],2]==={{0,4,4,6,6},{1,6,6,4,6}} &&
  And@@Table[With[{rows=bridgeRows[ds["bridge"],x]},
    Max[Differences[rows[[All,5]]]]<=0 &&
    Max[Drop[rows[[All,3]],2]-Drop[rows[[All,3]],-2]]<=0],{x,{1,2,4,68}}],
  "cap reuse, price rise and sliding maximum"];

(* Run the same modules and held button callbacks as the front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,key_:"clock",i_:1,m_:"Lean",part_:body] :=
  Block[{tab=which,id=key,sel=i,mode=m,pair=If[key==="clock","broken",key],plan=If[key==="clock","sketch",key],
    trial=i,g=3,p=2,n=5,x=4,j=0,example=If[key==="clock","low",key],high=i},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",id="",sel=0,pair="",plan="",trial=0},
  ReleaseHold[act];{tab,id,sel,pair,plan,trial}];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
Do[check[renders[show[z]] && Check[Head[ToBoxes[show[z,"clock",1,"Lean",controls],StandardForm]]=!=Symbol,False],z],{z,tabs}];
opens=click /@ actions[show["Overview"]];
Do[With[{k=c["id"],ts=trace[c]},
  If[sketchQ[c],
    check[MemberQ[opens,{"Reader","",0,"",k,1}] &&
      And@@Table[renders[show["Reader",k,i]],{i,First[ts]["tested"]}],{"reader",k}],
    check[MemberQ[opens,{"Proof",k,initial[c],"","",0}] &&
      And@@Flatten[Table[renders[show["Proof",k,i,m]],{i,Max[1,Length[ts]]},{m,{"Lean","Proposal"}}]],{"proof",k}]]],{c,cs}];
Do[check[renders[show["Compare",Last[ab]]] && Length[actions[show["Compare",Last[ab]]]]===2,ab],{ab,comparePairs}];
bridgeClicks=click /@ actions[show["Bridge"]];
check[And@@Table[With[{name=If[i===3,"ceiling","cap"],key=If[i===1,"half","bridge"]},
    bridgeClicks[[i,1;;3]]==={"Proof",key,First[FirstPosition[names[trace[ds[key]]],name]]}],{i,3}] &&
  Last[bridgeClicks][[{1,4}]]==={"Compare","stride"} &&
  MemberQ[click /@ actions[show["Proof","bridge"]],{"Bridge","",0,"","",0}] &&
  MemberQ[click /@ actions[show["Proof","clock"]],{"Compare","",0,"broken","",0}] &&
  MemberQ[click /@ actions[show["Clock"]],{"Proof","clock",1,"","",0}],
  "cap, ceiling, clock and comparison links"];
Do[With[{ts=trace[c]},Do[
  With[{dest=click /@ actions[show["Proof",c["id"],i]]},
    Do[check[MemberQ[dest,{"","",First[FirstPosition[names[ts],u]],"","",0}],
      {"dependency link",c["id"],i,u}],{u,ts[[i]]["uses"]}]],{i,Length[ts]}]],{c,Select[cs,!sketchQ[#]&]}];
extras=D217LocalData[];
check[AssociationQ[extras] && D217LocalData[localFile<>".missing"]===$Failed &&
  status /@ Lookup[extras,{"window","wide","low","low2"}]==={"proved","miss","partial","partial"} &&
  AllTrue[Keys[extras],renders[show["Windows & locks",#]]&],"all window and lock controls"];
check[!windowQ[ReplacePart[extras["window"],{Key["result"],Key["trace"],1,Key["cap"]}->2]] &&
  !windowQ[ReplacePart[extras["wide"],{Key["result"],Key["trace"],1,Key["witness"],Key["y"]}->0]] &&
  !lockQ[ReplacePart[extras["low"],{Key["result"],Key["trace"],1,Key["path"],2}->0]] &&
  !lockQ[ReplacePart[extras["low2"],{Key["result"],Key["status"]}->"proved"]],
  "changed tail, width witness, lock path or global credit"];
Do[With[{c=extras[k]},With[{rr=lockRows[c,h],m=2^First[trace[c]]["width"]},
  check[Mod[rr[[All,2]],m]===Mod[rr[[All,3]],m]===rr[[All,4]] &&
    renders[show["Windows & locks",k,h]],{"control and upper bits",k,h}]]],{k,{"low","low2"}},{h,{0,1,2,3,7,15,31}}];
check[Last[lockRows[extras["low"],2]]==={6,9,1865,9} && Last[lockRows[extras["low2"],2]]==={2,5,41,1},
  "full values versus low bits"];
Print["D2.17 passed both notebook inputs, 14 verdicts, dependency checks, clock examples, sketch replay, moving prices, windows, locks and navigation."];
End[];Exit[0];
