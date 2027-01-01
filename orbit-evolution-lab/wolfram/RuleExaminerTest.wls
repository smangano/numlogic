(* Evaluate the notebook inputs with an unrelated working directory.
   The inputs below belong to the local notebook, never to a proposal. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"RuleExaminer.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`RuleExaminer`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{a=q},Head[a]===Column && Head[ToBoxes[a,StandardForm]]===TagBox],False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  RuleExaminerData[report<>".missing"]===$Failed &&
  RuleExaminerData[FileNameJoin[{testHere,"RuleExaminer.wl"}]]===$Failed &&
  renders[RuleExaminerView[report<>".missing"]],"both notebook inputs and data errors"];
data=RuleExaminerData[];
check[validQ[data] && Length[data["public"]]===30 &&
  statusCount[data,"price","proved"]===23 && statusCount[data,"block","proved"]===1 &&
  Lookup[Select[data["public"],!MemberQ[Lookup[#,rules],"proved"]&],"code"]===
    {5022,13814,13820,28935,40338,40554} &&
  Length /@ (data["readers"][#]["end"]& /@ {13815,17169,40374})==={204,39,38} &&
  statusCount[data,"combined","excluded"]===5 && statusCount[data,"combined","proved"]===0 &&
  SelectFirst[data["public"],#["code"]===13820&]["combined"]==="open","public outcomes"];
check[!validQ[ReplacePart[data,{"rules",1,"status"}->"rejected"]] &&
  !validQ[ReplacePart[data,{"public",1,"price"}->"untested"]] &&
  !validQ[ReplacePart[data,{"budget","spent"}->1]] &&
  !validQ[ReplacePart[data,{"search","cases",1,"data",4}->{0}]] &&
  !validQ[ReplacePart[data,{"budget","searchTurns"}->1]] &&
  !validQ[ReplacePart[data,{"budget","ruleFirstOutput"}->24000]] &&
  !validQ[ReplacePart[data,{"budget","searchFirstOutput"}->8000]] &&
  !validQ[ReplacePart[data,{"budget","ruleOutput"}->8000]],"altered data"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,__,_}]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_,TrackedSymbols:>{tab}|{tab,method}]]:>HoldComplete[z],Infinity];
check[body=!=$Failed && Length[controls]===2,"body and navigation"];
show[t_,m_:"price",i_:1,ix_:1,part_:body] := Block[{d=data,tab=t,method=m,idx=i,control=ix,
  code=defaults[m],text=initial[defaults[m]],offset=0,pairs=data["budget"]["pilot"],
  trial=1,turnIdx=1,sampleIdx=1,turns=data["budget"]["ruleTurns"],finderTurns=data["budget"]["searchTurns"],
  ruleOut=data["budget"]["ruleOutput"],searchOut=data["budget"]["searchOutput"],
  probe=11502,pos=firstSlot[data,11502],edit="saved"},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
Do[check[renders[show[t]],{t,"panel"}];
  Do[check[Check[ToBoxes[show[t,"price",1,1,p],StandardForm];True,False],{t,"navigation"}],{p,controls}],{t,tabs}];
Do[check[renders[show["Rejections","price",1,j]],{j,"negative control"}],{j,Length[data["controls"]]}];
links=actions[show["Coverage"]];
check[Length[links]===Total[statusCount[data,#,"proved"]& /@ rules],"all proved cells clickable"];
visits=Map[Function[action,Block[{tab="",d=data,method="",idx=0},ReleaseHold[action];
  {tab,method,idx}]],links];
check[Sort[visits]===Sort[Flatten[Table[If[row[m]==="proved",{{"Examiner",m,caseIndex[data,m,row["code"]]}},{}],
  {row,data["public"]},{m,rules}],2]],"all public links point at their certificates"];
Do[With[{m=r["id"]},
  check[renders[show["Orbit examples",m]],{m,"worked example"}];
  Do[With[{card=show["Examiner",m,j]},
      check[renders[card] && Block[{d=data,tab="",method=m,idx=j,text="",offset=4,code=0},ReleaseHold[First[actions[card]]];
        tab==="Orbit examples" && code===r["cases"][[j]]["code"] && text===initial[code] && offset===0 &&
          renders[example[data,m,code,text,offset]]],{m,j,"example links"}]],
    {j,Length[r["cases"]]}]],{r,data["rules"]}];
check[number["-2"]===$Failed && number["1+1"]===$Failed && number["0"]===0 &&
  number["1000000000"]===$Failed && renders[example[data,"combined",13820,"x",1]],"inert input"];
p=trace[data,"price",315,7,0];q=trace[data,"block",14247,48260,0];z=trace[data,"combined",13820,3,0];
check[p["values"]==={7,8,12} && p["measure"]==={8,6,8} &&
  trace[data,"price",315,7,1]["measure"]==={6,8,6} && trace[data,"price",315,7,2]["values"]==={12,18,27} &&
  First[q["widths"]]===16 && Last[q["widths"]]===18 && q["limit"]===21 &&
  z["measure"]==={14,26,80,56,74,80,80,21,50} && z["limit"]===80 && AllTrue[{p,q,z},#["pass"]&],
  "315, 14247 and 13820 examples"];
Do[check[AllTrue[{0,1,7,371,1234567},trace[data,"price",c,#,0]["pass"]&],
  {c,"new baseline prices"}],{c,{13815,17169,40374}}];
check[Length[data["examples"]]===13 && KeyExistsQ[data["examples"],11502],"intermediate tasks"];
Do[Module[{j=firstSlot[data,c],ok,fail},
    ok=checkCredits[data,c,j,"saved"];
    fail=checkCredits[data,c,j,"erase"];
    check[TrueQ[ok["pass"]] && ok["now"]>0 && fail["now"]===0 && !fail["pass"] &&
      Lookup[First[fail["failed"]],{"label","lhs","rhs"}]==={"Start on 0 · present",1,0} &&
      renders[search[data,c,j,"erase",Identity]] && renders[search[data,c,j,"lower",Identity]],
      {c,"search arithmetic and removed start entry"}]],
  {c,Keys[data["examples"]]}];
lowered=checkCredits[data,11502,firstSlot[data,11502],"lower"];
check[Lookup[lowered,{"saved","now"}]==={4,3} && Length[lowered["failed"]]===1 &&
  Lookup[First[lowered["failed"]],{"label","lhs","rhs"}]==={"Digit 1 · cost",5,4},
  "11502 single-unit credit shortfall"];
buttons=actions[show["Search"]];
check[Length[buttons]===27 && Sort[Map[Function[action,Block[{pos=-1,edit="erase"},ReleaseHold[action];
    If[edit==="saved",pos,$Failed]]],buttons]]===Range[0,26],"every credit cell clickable"];
reset=First[actions[show["Search","price",1,1,First[controls]]]];
check[Block[{d=data,probe=321,pos=-1,edit="erase"},ReleaseHold[reset];
  pos===firstSlot[d,probe] && edit==="saved"],"restore first credit"];
check[trace[data,"combined",27736,0,0]["measure"]==={4,3,4} &&
  trace[data,"combined",27736,3,0]["measure"]==={2,4,3},"synthetic combined rule needs both earlier terms"];
Do[check[renders[example[data,m,defaults[m],x,32]],{m,x,"last offset"}],{m,rules},{x,{"0","999999999"}}];
check[!validQ[ReplacePart[data,{"practice",2,"credit"}->True]] &&
  !validQ[ReplacePart[data,{"practice",1,"turns",1,"outputTokens"}->24000]] &&
  !validQ[ReplacePart[data,{"practice",1,"spent"}->1]] &&
  !validQ[ReplacePart[data,{"practice",3,"cases",3,"result"}->"false"]] &&
  !validQ[ReplacePart[data,{"budget","ruleTurns"}->5]],"retained attempts and budget tampering"];
check[data["practiceSource"][[1,1]]["check"]===data["practiceSource"][[1,2]]["check"] &&
  data["practiceSource"][[1,1]]["proof"]=!=data["practiceSource"][[1,2]]["proof"] &&
  Length[data["practiceSource"][[2,1]]["obligations"]]===1 &&
  practiceSource[ReplacePart[data["practice"][[1]],{"turns",1,"outputTokens"}->1]]===$Failed,
  "linked practice terms and usage mismatch"];
check[practiceOrbit[42390,1]===ConstantArray[1,8] &&
  practiceOrbit[42390,2]==={2,3,4,6,9,13,19,28} && practiceOrbit[21566,2]===Range[2,9],
  "two control orbits and two seeds"];
Do[With[{z=data["practice"][[w]]},
    Do[With[{card=practice[data,w,n,k,(turnIdx=#)&,(sampleIdx=#)&]},
        check[renders[card] && !FreeQ[card,_OpenerView],{w,n,k,"practice card"}];
        check[Block[{turnIdx=0,sampleIdx=0},
          Map[Function[action,ReleaseHold[action];turnIdx],Take[actions[card],Length[z["turns"]]]]===
            Range[Length[z["turns"]]] &&
          Map[Function[action,ReleaseHold[action];sampleIdx],Drop[actions[card],Length[z["turns"]]]]===
            Range[Length[z["cases"]]]],{w,n,k,"practice navigation"}]],
      {n,Length[z["turns"]]},{k,Length[z["cases"]]}];
    If[w>1,Do[With[{vs=practiceOrbit[cell["code"],If[w==3,1,2]]},
        check[(vs[[4]]===vs[[5]])===(cell["result"]==="true"),{w,cell["code"],"finite check"}]],
      {cell,z["cases"]}]]],{w,3}];
bb=data["budget"];
a=estimate[bb,bb["pilot"],4,2,24000,8000];
mid=estimate[bb,bb["intermediate"],4,2,24000,8000];
f=estimate[bb,bb["full"],4,2,24000,8000];
check[a["calls"]===48 && mid["calls"]===96 && f["calls"]===384 &&
  usd[a["perAttempt"]]==="$0.448" && usd[a["rule"]]==="$0.336" && usd[a["search"]]==="$0.112" &&
  usd[a["total"]]==="$3.584" && usd[mid["total"]]==="$7.168" && usd[f["total"]]==="$28.672" &&
  ceilingUSD[a["total"]]==="$3.59" && ceilingUSD[mid["total"]]==="$7.17" && ceilingUSD[f["total"]]==="$28.68" &&
  ceilingUSD[estimate[bb,4,4,1,24000,8000]["total"]]==="$3.14" &&
  usd[estimate[bb,4,1,1,24000,8000]["total"]]==="$1.60" &&
  usd[estimate[bb,32,1,1,8000,4000]["total"]]==="$10.24",
  "two finder turns, cumulative ceilings and first draft output caps"];
Do[check[renders[budget[bb,pairs,n,k,24000,8000]] &&
    estimate[bb,pairs,n,k,24000,8000]["total"]===
      pairs/4 {{1600000,2752000,2944000,3136000},{2048000,3200000,3392000,3584000}}[[k,n]]/10^6,
  {n,k,pairs,"shared output limits"}],{n,4},{k,2},{pairs,{4,8,32}}];
toggle=actions[show["Cost plan","price",1,1,First[controls]]];
check[Block[{ruleOut=0,searchOut=0,pairs=0,turns=0,finderTurns=0},Length[toggle]===3 &&
  Table[ReleaseHold[trigger];{pairs,turns,finderTurns,ruleOut,searchOut},{trigger,toggle}]===
  {{4,4,2,24000,8000},{8,4,2,24000,8000},{32,4,2,24000,8000}}],"cost plan presets"];
Print["Offline examiner passed both notebook inputs, seven panels, three practice cases and their orbit checks, ",
  Length[links]," public links, 13 search certificates and perturbations, ",Length[data["controls"]],
  " negative controls and all eight combinations of rule and finder turns."];
End[];
Exit[0];
