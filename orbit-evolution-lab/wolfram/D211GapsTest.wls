(* Run the trusted notebook inputs independently of the process directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D211Gaps.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D211Gaps`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D211GapsData[reportFile<>".missing"]===$Failed && Head[D211GapsView[reportFile<>".missing"]]===Column &&
  D211GapsData[FileNameJoin[{here,"D211Gaps.nb"}]]===$Failed,"notebook inputs, boxes and report checks"];
rows=D211GapsData[];
check[Dimensions[rows]==={400,11} && !dataQ[Delete[rows,50]] && !dataQ[ReplacePart[rows,{2,1}->1]] &&
  !dataQ[ReplacePart[rows,{1,2}->2]] && !dataQ[ReplacePart[rows,{1,5}->1]] &&
  !dataQ[ReplacePart[rows,{1,11}->3]],"gap order, odd multipliers and forced differences"];
check[choice[True,"399","400"]==={399,1} && choice[True,"0","400"]==={0,400} &&
  choice[False,"400","400"]==={400,400} && switch[True,"5","11"]==="6" &&
  switch[False,"5","6"]==="11" && choice[False,"0","0"]===$Failed &&
  AllTrue[{"-1","0","1+2","401","0.5",""},choice[True,"0",#]===$Failed&],"decimal entries and bounds"];

(* Check each one-byte transition and exact reconstruction beyond machine size. *)
raw=makeTable[decode[1494]];
check[forward[[All,1]]==={{2,3},{2,1},{2,0}} && backward[[All,1,1]]==={0,0,0} &&
  And@@Flatten[Table[With[{r=raw[[q,x+1]]},backward[[q,r[[2]]+1]]==={r[[1]],x}],{q,1,3},{x,0,255}]],
  "inverse table and zero padding"];
Do[check[tick[x]===OrbitEvolutionLab`D28Clocks`Private`tick[decode[14031],x] &&
  scan[inverse[x],raw]===x && inverse[scan[x,raw]]===x &&
  StringReplace[First[decimal[x]],"\n"->""]===IntegerString[x],{"scanner or decimal display",x}],
  {x,Join[Range[0,255],{256,511,2^400,5 2^400,2^1208-1}]}];
Do[With[{a=build[rows[[1]],0,mode]},
  check[If[mode==="route",a["starts"]==={1,2} && a["times"]==={1,1},
    a["starts"]==={5,10} && a["times"]==={3,7} && a["clock"]==={0,2}],"first gap"]],{mode,Keys[tasks]}];
even=build[rows[[6]],6,"route"];odd=build[rows[[6]],5,"clock"];
check[even["chain"]==={9,27,45,119,17,51,85} && odd["ending"]===170 && even["starts"]==={5440,348160} &&
  even["paths"]===odd["paths"] && even["paths"][[All,7]]==={9,576} && odd["times"]==={13,20} &&
  build[ReplacePart[rows[[6]],6->15],6,"route"]===$Failed,"even and odd lifts and altered hit"];
Do[With[{a=build[rows[[d]],k,mode]},check[AssociationQ[a] && DuplicateFreeQ[a[mode]] &&
  a["starts"]===(a["ending"] 2^{k,k+d}) && a["paths"][[All,1+k+Mod[k,2]]]===a["bases"],
  {"lifted large paths",d,k,mode}]],{mode,Keys[tasks]},{d,{1,395,397,400}},{k,{399,400}}];

(* Evaluate each held pane and its navigation controls. *)
{body}=Cases[viewer,HoldPattern[Dynamic[u_Module,___]]:>HoldComplete[u],Infinity];
show[z_,mode_:"route",x_:"6",y_:"12",p_:True,t_:-1] :=
  Block[{tab=z,task=mode,pair=p,left=x,right=y,cursor=t},ReleaseHold[body]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",task="route",pair=True,left="6",right="12",cursor=-1},
  ReleaseHold[act];{tab,task,pair,left,right,cursor}];
Do[check[Check[AllTrue[{show[z,mode,"0","1"],show[z,mode,"400","400",False],show[z,mode,"399","400",True,1]},
  Head[#]===Column && Head[ToBoxes[#]]===TagBox&],False],{z,mode}],{z,tabs},{mode,Keys[tasks]}];
check[click[First[actions[show["Compare"]]]]==={"Lift","route",True,"6","12",6} &&
  click[Last[actions[show["Paths"]]]][[-1]]===20 &&
  click[Last[actions[show["Evidence","route","0","400"]]]]==={"Compare","clock",False,"6","400",-1} &&
  Head[show["Compare","clock","0","401"]]===Framed &&
  Head[show["Paths","clock","400","400",False,2958]]===Column,"navigation, invalid fields and final tick"];
Print["D2.11 notebook passed all four panels, byte tables, inverse lifts, hit checks and large inputs."];

replay[] := Module[{n=0,ticks=0,a},
  Do[a=build[r,0,mode];
    check[AssociationQ[a] && DuplicateFreeQ[a[mode]],{"base witness",First[r],mode}];
    ticks+=Total[a["times"]];++n,{r,rows},{mode,Keys[tasks]}];
  check[n===800 && ticks===1023461,"path totals"];
  Print["Replayed "<>ToString[n]<>" base pairs in "<>ToString[ticks]<>" ticks."]];
If[MemberQ[Join[$ScriptCommandLine,$CommandLine],"--full"],replay[]];
End[];Exit[0];
