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
  statusCount[data,"combined","excluded"]===5 && statusCount[data,"combined","proved"]===0 &&
  SelectFirst[data["public"],#["code"]===13820&]["combined"]==="open","public outcomes"];
check[!validQ[ReplacePart[data,{"rules",1,"status"}->"rejected"]] &&
  !validQ[ReplacePart[data,{"public",1,"price"}->"untested"]] &&
  !validQ[ReplacePart[data,{"budget","spent"}->1]],"altered data"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,__,_}]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_,TrackedSymbols:>{tab}|{tab,method}]]:>HoldComplete[z],Infinity];
check[body=!=$Failed && Length[controls]===2,"body and navigation"];
show[t_,m_:"price",i_:1,ix_:1,part_:body] := Block[{d=data,tab=t,method=m,idx=i,control=ix,
  code=defaults[m],text=initial[defaults[m]],offset=0,pairs=data["budget"]["pilot"],
  in=data["budget"]["inputTokens"],out=data["budget"]["outputTokens"]},ReleaseHold[part]];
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
check[trace[data,"combined",27736,0,0]["measure"]==={4,3,4} &&
  trace[data,"combined",27736,3,0]["measure"]==={2,4,3},"synthetic combined rule needs both earlier terms"];
Do[check[renders[example[data,m,defaults[m],x,32]],{m,x,"last offset"}],{m,rules},{x,{"0","999999999"}}];
bb=data["budget"];
a=estimate[bb,bb["pilot"],bb["inputTokens"],bb["outputTokens"]];
f=estimate[bb,bb["full"],bb["inputTokens"],bb["outputTokens"]];
check[a["calls"]===16 && f["calls"]===128 && usd[a["perAttempt"]]==="$0.16" &&
  usd[a["total"]]==="$1.28" && usd[f["total"]]==="$10.24" &&
  usd[f["total"]-a["total"]]==="$8.96" && usd[estimate[bb,1,1000,1000]["total"]]==="$0.024",
  "paired attempt costs, two calls sharing a token budget"];
toggle=actions[show["Cost plan","price",1,1,First[controls]]];
check[Block[{in=0,out=0,pairs=0},ReleaseHold[Last[toggle]];{pairs,in,out}==={32,20000,12000} &&
  (ReleaseHold[First[toggle]];{pairs,in,out}==={4,20000,12000})],"cost plan presets"];
Print["Offline examiner passed both notebook inputs, five panels, ",Length[links],
  " public certificate links, ",Length[data["controls"]]," negative controls, every archived reader and the cost calculator."];
End[];
Exit[0];
