(* Evaluate trusted notebook inputs with the working directory elsewhere. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D213Ingredients.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D213Ingredients`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D213IngredientsData[reportFile<>".missing"]===$Failed && Head[D213IngredientsView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
data=D213IngredientsData[];cs=data["cases"];ds=AssociationThread[Lookup[cs,"code"],cs];
runs=Flatten[Lookup[cs,"runs"]];attempts=Flatten[Lookup[runs,"trace"]];
check[Length[runs]===62 && Lookup[Counts[Lookup[attempts,"outcome"]],{"accepted","witness","unsat"}]==={39,222,60} &&
  Count[Lookup[runs,"method"],"transfer"]===20 && Count[Lookup[Lookup[cs,"counter"],"winner"],_Association]===2,
  "public controls, comparisons and marked-run checks"];
c=ds[23649];rows=c["rows"];a=wins[c]["Generate"]["reader"];
check[ledger[a,0]==={{0,"End",0,0,0}} && ledger[a,1]==={{0,1,2,1,1},{2,"End",2,2,3}} &&
  comparison[rows,a,1]==={{1,1,1,2,3},{2,2,3,0,3}} &&
  comparison[rows,a,68]==={{68,7,15,0,15},{102,7,10,2,12}} &&
  comparison[decode[315],Append[a,"gap"->2],68][[All,1]]==={68,102,153},"empty, fee, flush and two ticks"];
check[Length[terms]===259 && Length[ordered]===16 && ordered["reader(2,0)"]==={0,1,0,0} &&
  shape[rows,"scan(bit)"]===a["next"] && shape[rows,"lag(scan(bit))"]===wins[c]["Without"]["reader"]["next"] &&
  shape[rows,"unknown(bit)"]===$Failed && advance[rows,{"skip","parity"},{0,0},1]==={1,0},
  "compiled definitions and inert unknown names"];
check[AllTrue[{"","-1","1+1",IntegerString[2^256]},seedValue[#]===$Failed&] &&
  seedValue[IntegerString[2^256-1]]===2^256-1,"decimal input limits"];
check[!reportQ[Append[data,"budget"->32]] && !reportQ[Append[data,"cases"->Most[cs]]] &&
  !readerQ[ReplacePart[a,{Key["pay"],1}->0]] && !readerQ[Append[a,"gap"->3]] &&
  !witnessQ[rows,{0,0},1,0] && witnessQ[rows,{0,0},1,1],"budget, roster, prices, gap and false witness"];
bad[path_,value_] := !reportQ[ReplacePart[data,Join[{Key["cases"],1},path]->value]];
check[bad[{Key["rows"],1},{0,0}] && bad[{Key["runs"]},Most[c["runs"]]] &&
  bad[{Key["runs"],1,Key["winner"],Key["reader"],Key["next"],1},0] &&
  bad[{Key["runs"],2,Key["trace"],1,Key["witness"]},0] &&
  bad[{Key["runs"],8,Key["comparison"],Key["equal"],Key["pairs"]},4] &&
  bad[{Key["runs"],9,Key["source"]},23649],"altered rows, incomplete runs, transitions, witness, comparison and transfer"];
check[samePricesQ[<|"equal"->True,"pairs"->5|>,a,wins[c]["Without"]["reader"]] &&
  !samePricesQ[<|"equal"->True,"pairs"->5|>,a,ReplacePart[a,{Key["pay"],2}->2]] &&
  samePricesQ[<|"equal"->False,"seed"->21,"left"->8,"right"->6|>,
    wins[ds[25902]]["Generate"]["reader"],wins[ds[25902]]["Without"]["reader"]],
  "same numeric price despite new memory and a separating input"];

(* Exercise the held interfaces and callbacks without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,id_:23649,name_:"Generate",x_:"1",j_:0,part_:body] :=
  Block[{tab=which,code=id,sel=name,seed=x,k=j},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=0,sel="",seed="",k=9},ReleaseHold[act];{tab,code,sel,seed,k}];
grids[obj_] := Cases[obj,Grid[grid_,___]:>Rest[grid],Infinity];
Do[check[Check[Head[show[z]]===Column && MemberQ[{Column,String},Head[show[z,23649,"Generate","1",0,controls]]],False],z],
  {z,tabs}];
Do[With[{id=d["code"],name=runName[r],w=r["winner"]},
  check[Check[Head[show["Tables",id,name]]===Column && Head[show["Attempts",id,name]]===Column &&
    Length[First[grids[show["Attempts",id,name]]]]===r["attempts"] &&
    Head[show["Read bits",id,name]]===If[w===Null,Framed,Column],False],{id,name}];
  If[w=!=Null,Do[With[{v=comparison[d["rows"],w["reader"],x]},
    check[Last[Last[v]]<=Last[First[v]],{id,name,x}]],{x,Join[Range[0,63],{68,256,2^256-1}]}]]],
  {d,cs},{r,d["runs"]}];
check[MemberQ[click /@ actions[show["Search"]],{"Attempts",23649,"Base","",0}] &&
  MemberQ[click /@ actions[show["Transfer"]],{"Attempts",23649,"From 11502","",0}] &&
  First[click[First[actions[show["Tables"]]]]]==="Read bits" &&
  click[Last[actions[show["Attempts",25902,"Without"]]]]==={"Read bits",0,"","21",0} &&
  Last[click[First[actions[show["Read bits"]]]]]===1,"navigation and distinguishing input"];
check[Head[show["Read bits",23649,"Generate","1+1"]]===Framed &&
  Length[grids[show["Read bits",23649,"Generate","0"]][[2]]]===2 &&
  Length[grids[show["Read bits",23649,"Generate",IntegerString[2^256-1]]][[2]]]===258,
  "invalid, empty and long inputs"];
Print["D2.13 passed notebook inputs, 62 runs, 321 attempts, 222 witnesses, price comparisons and navigation."];
End[];Exit[0];
