(* Evaluate the two trusted input cells from a different working directory.
   All text supplied by the driver is inert, including the Lean examples. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"MeteredDriver.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`MeteredDriver`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{obj=q},Head[obj]===Column && Head[ToBoxes[obj,StandardForm]]===TagBox],False];
data=MeteredDriverData[];
check[validQ[data] && Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,
  "local files and notebook inputs"];
check[read["meter.json","wrong"]===$Failed && read["missing.json",meterSHA]===$Failed &&
  read["prompts.json",warmupSHA]===$Failed && read[FileNameJoin[{"offline","prompts.json"}],promptsSHA]===$Failed &&
  renders[panel[$Failed]],"missing or altered files"];
check[data["version"]===3 && Lookup[data["runs"],"scenario"]===
  {"normal","bad-json","cutoff","all-cutoff","missing-usage","cap","pilot"},
  "version 3 controls in order"];
check[!validQ[ReplacePart[data,"version"->2]] && !validQ[ReplacePart[data,"spent"->1]] &&
  !validQ[ReplacePart[data,"approvedPairs"->1]] && !validQ[ReplacePart[data,{"runs",1,"spent"}->1]] &&
  !validQ[ReplacePart[data,"warmup"->data["prompts"]]] &&
  !validQ[ReplacePart[data,{"warmup","repair","instructions"}->42]] &&
  !validQ[ReplacePart[data,{"prompts","finder","input"}->42]] &&
  !validQ[ReplacePart[data,{"prompts","finderRepair","instructions"}->42]] &&
  !validQ[ReplacePart[data,{"runs",7,"calls",4,"turn"}->1]] &&
  !validQ[ReplacePart[data,{"runs",1,"chargedMicros"}->123]] &&
  !validQ[ReplacePart[data,{"runs",1,"calls",1,"maxOutput"}->99999]] &&
  !validQ[ReplacePart[data,{"runs",1,"calls",1,"chargedMicros"}->1]],
  "rejected malformed data"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,_,_,_,_,_,_}]]:>HoldComplete[z],$Failed,Infinity];
nav=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,_,_}]]:>HoldComplete[z],$Failed,Infinity];
check[body=!=$Failed && nav=!=$Failed,"navigation and body"];
show[t_,s_:"normal",idx_:1,p_:1,key_:"initial",prop_:"instructions",part_:body,goal_:"warmup"] :=
  Block[{d=data,tab=t,scenario=s,call=idx,pair=p,objective=goal,ex=key,field=prop},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,a_,___]]:>HoldComplete[a],Infinity];
Do[check[renders[show[t]] && Check[ToBoxes[show[t,"normal",1,1,"initial","input",nav],StandardForm];True,False],
  {t,"initial view"}],{t,tabs}];
Do[Module[{s=r["scenario"],n=Length[r["calls"]],v,c,buttons},
  If[n===0,check[renders[show["Call ledger",s]],"preflight refusal"]];
  Do[
    c=r["calls"][[i]];v=balances[r,i];
    check[renders[show["Call ledger",s,i]] && Length[Cases[show["Call ledger",s,i],_Graphics,Infinity]]===3,
      {s,i,"ledger and three balance bars"}];
    check[Total /@ v===ConstantArray[r["limitMicros"],3] && Min[v]>=0 &&
      v[[1,3]]-v[[2,3]]===c["reservedMicros"] && v[[3,3]]===c["availableMicros"] &&
      v[[3,3]]-v[[2,3]]===c["reservedMicros"]-c["chargedMicros"]-c["heldMicros"],
      {s,i,"reconcile each reservation"}];
    buttons=actions[show["Call ledger",s,i,1,"initial","input",nav]];
    check[Length[buttons]===2 && Block[{call=0},ReleaseHold[First[buttons]];call===Max[1,i-1]] &&
      Block[{call=0},ReleaseHold[Last[buttons]];call===Min[n,i+1]],{s,i,"bounded navigation"}],
    {i,n}]],{r,data["runs"]}];
check[run[data,"cap"]["limitMicros"]===143999 && run[data,"cap"]["availableMicros"]===run[data,"cap"]["limitMicros"] &&
  run[data,"missing-usage"]["heldMicros"]===144000 && run[data,"missing-usage"]["chargedMicros"]===0 &&
  run[data,"bad-json"]["calls"][[1]]["chargedMicros"]>0 && run[data,"cutoff"]["calls"][[1]]["chargedMicros"]>0,
  "invalid answers count, unknown usage stays held, unaffordable calls stay unsent"];
cutoff=run[data,"cutoff"];
both=run[data,"all-cutoff"];
check[cutoff["status"]==="completed" && values[cutoff["calls"],"outcome"]==={"incomplete"} &&
  values[cutoff["calls"],"outputTokens"]==={12000} && cutoff["heldMicros"]===0 &&
  !validQ[ReplacePart[data,{"runs",3,"status"}->"halted"]] &&
  !validQ[ReplacePart[data,{"runs",3,"calls",1,"outcome"}->"proved"]],
  "one incomplete reply closes the attempt with no credit"];
check[both["status"]==="halted" && both["reason"]==="first two replies incomplete" &&
  both["limitMicros"]===3584000 && both["availableMicros"]>0 && both["heldMicros"]===0 &&
  values[both["calls"],"outcome"]==={"incomplete","incomplete"} &&
  values[both["calls"],"turn"]==={1,1} && values[both["calls"],"arm"]==={"feedback","retry"} &&
  values[both["calls"],"outputTokens"]==={12000,12000} && both["chargedMicros"]===2 cutoff["chargedMicros"] &&
  !validQ[ReplacePart[data,{"runs",4,"reason"}->"insufficient budget"]] &&
  !validQ[ReplacePart[data,{"runs",4,"status"}->"completed"]] &&
  !validQ[ReplacePart[data,{"runs",4,"calls",2,"arm"}->"feedback"]],
  "two incomplete first drafts halt the pilot after separate attempts"];
pilot=run[data,"pilot"];
sample=Take[pilot["calls"],4];
check[Length[pilot["calls"]]===32 && values[sample,"kind"]==={"rule","rule","finder","finder"} &&
  values[sample,"turn"]==={1,2,1,2} && values[sample,"outcome"]==={"rejected","accepted","rejected","proved"} &&
  values[sample,"maxOutput"]==={12000,24000-First[sample]["outputTokens"],4000,8000-sample[[3]]["outputTokens"]} &&
  !attemptQ[ReplacePart[sample,{2,"maxOutput"}->24000]] &&
  !attemptQ[ReplacePart[sample,{4,"maxOutput"}->8000]] &&
  !attemptQ[ReplacePart[sample,{1,"outcome"}->"accepted"]] &&
  !attemptQ[ReplacePart[sample,{1,"outcome"}->"incomplete"]] &&
  !attemptQ[ReplacePart[sample,{2,"outcome"}->"incomplete"]] &&
  !attemptQ[ReplacePart[sample,{3,"outcome"}->"incomplete"]] &&
  !attemptQ[ReplacePart[sample,{3,"outcome"}->"proved"]] &&
  !attemptQ[ReplacePart[sample,{3,"outcome"}->"frozen"]] && !attemptQ[sample[[{1,3,2,4}]]],
  "correct repair charges, bounded stages and finality"];
Do[Module[{card=show["Paired attempts","pilot",1,i],calls,go},
   check[renders[card],{"pair",i}];
   go=actions[card];
   calls=Sort[Join[armCalls[pilot,i,"retry"],armCalls[pilot,i,"feedback"]]];
   check[Map[Function[b,Block[{tab="",scenario="",call=0},ReleaseHold[b];
      If[tab==="Call ledger" && scenario==="pilot",call,$Failed]]],go]===calls,
      {i,"each link opens the correct call"}];
   check[summary[pilot,i,"retry"][[3]]===0 && summary[pilot,i,"feedback"][[3]]===i-1 &&
     AllTrue[{"feedback","retry"},Function[arm,With[{s=summary[pilot,i,arm]},
       s[[2]]===2 && s[[4]]<=24000 && s[[5]]===2 && s[[6]]<=8000]]],
     {i,"history and shared output cap"}]],{i,4}];
(* FakeClient counts UTF-8 bytes in both request fields before dispatch. *)
firstCount[goal_] := 12+Ceiling[Length[ToCharacterCode[StringJoin[Values[data[goal]["initial"]]],"UTF8"]]/3];
check[firstCount["warmup"]=!=firstCount["prompts"] &&
  AllTrue[data["runs"],Function[r,r["calls"]==={} || First[r["calls"]]["countedInput"]===firstCount["warmup"]]],
  "the simulated first call uses the warm-up request"];
check[!FreeQ[show["Prompt review"],data["warmup"]["initial"]["instructions"]] &&
  Count[show["Prompt review","normal",1,1,"initial","instructions",nav],_SetterBar,Infinity]===2,
  "prompt selector opens on the warm-up objective"];
Do[With[{card=show["Prompt review","normal",1,1,key,prop,body,goal]},
  check[renders[card] && !FreeQ[card,data[goal][key][prop]] && !FreeQ[card,Scrollbars->True] &&
    FreeQ[card,_Button] && FreeQ[card,_Dynamic],{goal,key,prop,"scrollable exact text"}]],
  {goal,Keys[objectives]},{key,Keys[examples]},{prop,{"input","instructions"}}];
Print["Metered driver passed both notebook inputs, seven fake scenarios, all per-call balances, four paired comparisons and twenty prompt fields."];
End[];
Exit[0];
