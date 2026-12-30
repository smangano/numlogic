(* Run both notebook inputs with a working directory unrelated to the lab. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D27Discovery.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];

Begin["OrbitEvolutionLab`D27Discovery`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && D27DiscoveryData[reportFile<>".missing"]===$Failed &&
  Head[D27DiscoveryView[reportFile<>".missing"]]===Column,"notebook input cells and missing files"];
data=D27DiscoveryData[];ps=data["readers"];runs=data["runs"];hist=data["history"];
check[Lookup[runs,"attempts"]==={4478,10112,122370} && Lookup[runs,"submitted"]==={1,1,2} &&
  Lookup[Lookup[runs,"stats"],"fit_calls"]==={3246,4163,50187} &&
  Counts[period /@ Range[0,63]]===<|1->1,2->63|>,"published search counts and inferred stride"];
check[priceClasses[ps]==={{"guided","random"},{"ordered","m14"}} &&
  ps["guided"]["args"]=!=ps["random"]["args"] &&
  KeySort[ps["ordered"]["args"]]===KeySort[ps["m14"]["args"]] &&
  priceDifference[ps["guided"]["args"],ps["m14"]["args"]]===1,
  "global equivalence and a separating word"];
ref=ps["m14"]["args"];alt=adjusted[ref,True];
check[NestList[tick,4,4]==={4,6,9,14,9} && (price[ref,#]& /@ NestList[tick,4,4])==={4,6,4,6,4} &&
  (price[alt,#]& /@ {1,3})==={1,2} && tick[0]===0 && bits[0]==={} && price[ref,0]===0,
  "zero, one-tick price rise and broken fee"];
check[NestList[tick,68,2]==={68,102,153} &&
  Table[price[ps[m]["args"],#]& /@ {68,102,153},{m,Keys[ps]}]==={{14,8,10},{14,8,10},{12,10,8},{12,10,8}},
  "prices at 68"];
check[AllTrue[Join[Range[0,127],{2^255,2^256-1}],Function[x,
  phase[tick[x]]===-phase[x] && price[ps["guided"]["args"],x]-price[ref,x]===2 phase[x]]],
  "phase flip and price offset on sample inputs"];
check[seedValue["1+1"]===$Failed && seedValue["-1"]===$Failed && seedValue[""]===$Failed &&
  seedValue[IntegerString[2^256]]===$Failed && seedValue[IntegerString[2^256-1]]===2^256-1,"literal decimal input"];
samePrice[p_,x_] := Total[Times@@@featureRows[p["program"],x]]===price[p["args"],x];
Do[check[AllTrue[Join[Range[0,127],{315,2^256-1}],samePrice[p,#]&],"feature contributions"];
  bs=nodeBounds[p["body"]["nodes"]];
  check[Check[AllTrue[Range[Length[bs]],Head[certificateRow[p["args"],bs,#,Identity]]===Column&],False],
    "all certificate rows"];
  check[!packetQ[p["args"],ReplacePart[p["body"],{Key["nodes"],1,7}->99]] &&
    !packetQ[p["args"],ReplacePart[p["body"],{Key["nodes"]}->Rest[p["body"]["nodes"]]]] &&
    !winnerQ[ReplacePart[p,{Key["program"],Key["width"]}->2],2],"tampered credit, missing bound and changed width"],
  {p,Values[ps]}];
flags=<|"next"->{0,0},"width"->1,"terms"->{term["ever",0,2],term["parity",1,3]}|>;
check[programQ[flags] && AllTrue[Range[0,31],samePrice[<|"program"->flags,"args"->compileReader[flags,2]|>,#]&] &&
  price[compileReader[flags,2],2]===7 && !programQ[Append[flags,"next"->{0,0,1,1}]],
  "ever, parity and unreachable memory"];
check[!runQ[ReplacePart[Last[runs],{Key["checkpoints"],1,Key["attempts"]}->9999],2] &&
  !runQ[ReplacePart[First[runs],{Key["stats"],Key["no_fit"]}->0],2] &&
  !reportQ[ReplacePart[data,{Key["clock"],Key["gap"]}->1]],"tampered search statistics"];
check[AllTrue[hist,historyCaseQ] && !historyCaseQ[ReplacePart[First[hist],
    {Key["collision"],1,Key["point"],4}->5]] &&
  !historyCaseQ[ReplacePart[Last[hist],{Key["obstruction"],1,Key["word"]}->{0}]] &&
  !historyCaseQ[ReplacePart[First[hist],{Key["backward"],1}->{}]],"history proofs, collisions and exclusions"];

(* Evaluate held Dynamic bodies and follow the buttons without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Which,___]]:>HoldComplete[z],$Failed,Infinity];
show[t_,m_,part_:body,x_:"68"] := Block[{tab=t,method=m,case=1,helper=1,k=0,seed=x,omit=False},ReleaseHold[part]];
Do[check[Check[MemberQ[{Column,DynamicModule},Head[show[t,m]]] &&
  MemberQ[{String,Row,Column},Head[show[t,m,controls]]],False],{t,m}],{t,tabs},{m,Keys[ps]}];
phaseDisplay[seed_] := With[{v=show["Prices",reference,body,seed]},
  {FirstCase[v,Grid[g_,___]/;Dimensions[g]==={10,7}:>g[[4;;6,4;;6]],$Failed,Infinity],
   FirstCase[v,Row[{_,_,a_Integer,_,_,b_Integer}]:>{a,b},$Failed,Infinity]}];
check[phaseDisplay["68"]==={{{2,1,0},{1,-1,1},{2,-2,2}},{22,18}} &&
  phaseDisplay["0"]==={{{"—","—","—"},{0,0,0},{0,0,0}},{0,0}},"phase and Q in Prices"];
check[Head[show["Orbit",reference,body,"2/0"]]===Style,"invalid seed in panel"];
click[obj_] := With[{f=FirstCase[obj,HoldPattern[Button[_,action_,___]]:>HoldComplete[action],$Failed,Infinity]},
  Block[{tab="",method="",k=3,seed="68",omit=True},ReleaseHold[f];{tab,method,k,seed,omit}]];
check[click[show["Comparison",reference]]==={"Measurement","guided",0,"4",False} &&
  click[show["Prices",reference]]==={"Measurement","guided",3,"68",False} &&
  click[show["Orbit",reference]]==={"Bit scan","",0,"68",True},"cross-tab navigation"];
certBody=FirstCase[show["Certificate","guided"],HoldPattern[Dynamic[z_certificateRow,___]]:>HoldComplete[z],$Failed,Infinity];
check[Block[{i=1},Head[ReleaseHold[certBody]]===Column],"certificate navigation"];
Print["D2.7 notebook passed both input cells, all search summaries, ",Length[ps]," readers, ",
  Length[priceClasses[ps]]," prices related by phase, all graph bounds, history fixtures, navigation and tamper checks."];
End[];Exit[0];
