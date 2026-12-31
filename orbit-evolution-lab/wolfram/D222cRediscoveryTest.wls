(* Evaluate both actual inputs from a different directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D222cRediscovery.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D222cRediscovery`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{a=q},Head[a]===Column && Head[ToBoxes[a,StandardForm]]===TagBox],False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D222cRediscoveryData[reportFile<>".missing"]===$Failed &&
  D222cRediscoveryData[FileNameJoin[{testHere,"D222cRediscovery.wl"}]]===$Failed &&
  renders[D222cRediscoveryView[reportFile<>".missing"]],"notebook cells and pin"];
cs=D222cRediscoveryData[];
all=Flatten[#["runs"]& /@ Values[cs]];
check[Keys[cs]===ids && Length[all]===21 && Total[Lookup[all,"trials"]]===1412 &&
  Counts[Lookup[all,"status"]]===<|"limit"->18,"closed"->3|> &&
  AllTrue[Select[all,!closed[#]&],#["states"]===131072 && Last[#["trace"]]["m"]<#["depth"]&],
  "tasks, completed checks and incomplete layers"];
check[seed["0"]===0 && seed["2+1"]===$Failed && seed["-1"]===$Failed &&
  seed[IntegerString[2^256]]===$Failed,"inert input"];
target=cs[14247];learner=run[target,222];control=run[target,0];
check[AllTrue[{learner,run[target,223]},#["solution"]===consecutive[14] && #["equivalent"] && !#["return"] &&
  #["trials"]===85 && Length[#["deletions"]]===13 && AllTrue[#["deletions"],Function[v,v["x"]>=0]]&] &&
  control["depth"]===18 && control["return"] &&
  Lookup[Select[control["deletions"],#["x"]===-1&],"i"]===Range[14,17],"three successful rules and deletions"];
check[phase[learner,81]["terms"]==={{0,0},{2,1}} && phase[learner,84]["terms"]===consecutive[5] &&
  !termsQ[<|"m"->2,"terms"->{{0,0},{0,1}}|>],"allowance, offset and duplicate tests"];
a=phase[control,14];ws=width /@ orbit[target["rows"],48260,14];
check[a["x"]===48260 && a["n"]===16 && ws==={16,17,18,19,17,18,19,20,21,19,17,18,19,17,18} &&
  violation[ws,a,16,0,True] && !violation[ws,a,16,0,False] &&
  capacity[ws,a,"Start"]===16 && capacity[ws,a,"Block"]===21 && capacity[ws,a,"Saved"]===16 &&
  !failedQ[target["rows"],Join[a,<|"x"->0|>],True],"direct failure and stronger premise"];
Do[With[{v=Last[u["trace"]]},
  Do[With[{w=width /@ orbit[target["rows"],x,32+v["m"]]},
    check[OrderedQ[Reverse[Table[need[w,v,j],{j,0,32}]]],{u["seed"],"capacity",x}]],
  {x,{0,1,3,48260,7008,2^85+307}}]],{u,Select[all,closed]}];

body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],Infinity];
show[t_,id_:14247,meth_:222,k_:85,part_:body,w_:1,start_:"48260",scale_:"Block",tick_:0] :=
  Block[{tab=t,code=id,s=meth,i=k,which=w,input=start,mode=scale,j=tick},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=14247,input="",s=0,i=14,which=1,mode="",j=-1},ReleaseHold[act];{tab,code,input,s,i,mode,j}];
check[Length[controls]===3 && body=!=$Failed,"navigation"];
check[renders[show["Comparison"]] &&
  (click /@ Take[actions[show["Comparison"]],-3])[[All,{4,5}]]==={{222,85},{223,85},{0,18}},
  "open three distinct methods"];
check[(click /@ actions[show["Replay",14247,0,14]])===
  {{"Orbit",14247,"48260",222,85,"Start",0},{"Orbit",14247,"48260",0,14,"Saved",0}},
  "compare the same input on two rules"];
check[First[click[First[actions[show["Proposals",14247,222,81]]]]]==="Replay" &&
  renders[show["Orbit",14247,222,85,body,1,"abc"]],"proposal navigation and invalid input"];
Do[With[{z=run[cs[id],meth]},With[{last=Length[z["trace"]]},
    Do[check[renders[show[t,id,meth,k]],{id,meth,k,t}],{t,Rest[tabs]},{k,{1,last}}];
    Do[check[Check[ToBoxes[show[t,id,meth,last,p],StandardForm];True,False],{id,meth,t,"controls"}],
      {t,tabs},{p,controls}];
    Do[check[renders[show["Deletion",id,meth,last,body,b]],{id,meth,"deletion",b}],{b,Length[z["deletions"]]}];
    Do[check[renders[show["Orbit",id,meth,last,body,1,"0",scale,32]],{id,meth,"orbit",scale}],
      {scale,{"Block","Start","Saved"}}]]],{id,ids},{meth,Keys[methods]}];
Print["D2.22c passed both notebook cells, five panels, 21 runs, 1,412 completed checks and 43 deletions."];
End[];
Exit[0];
