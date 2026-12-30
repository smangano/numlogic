(* Execute the notebook inputs from outside the lab. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D28Clocks.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];

Begin["OrbitEvolutionLab`D28Clocks`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D28ClocksData[reportFile<>".missing"]===$Failed && Head[D28ClocksView[reportFile<>".missing"]]===Column,
  "notebook inputs, formatting and missing report"];
data=D28ClocksData[];ds=AssociationThread[codes,data["cases"]];
all=Flatten[Lookup[Values[ds],"trials"]];
check[Length[all]===100 && Lookup[Counts[kind /@ all],{"clock","cycle","limit"}]==={6,89,5} &&
  Lookup[Select[all,kind[#]==="clock"&],"nodes"]==={14,14,24,24,29,29} &&
  Table[Length[shapes[n]],{n,4}]===sizes,"panel outcomes and prefix graph sizes"];
check[seedValue["1+1"]===$Failed && seedValue["-1"]===$Failed && seedValue[""]===$Failed &&
  seedValue[IntegerString[2^256]]===$Failed && seedValue[IntegerString[2^256-1]]===2^256-1,"literal decimal input"];
check[bits[0]==={} && NestList[tick[decode[315],#]&,68,2]==={68,102,153} &&
  NestList[tick[decode[1494],#]&,11,3]==={11,28,58,11} &&
  NestList[tick[decode[1494],#]&,3,2]==={3,0,0} &&
  NestList[tick[decode[14031],#]&,0,2]==={0,1,0},"canonical words, flush and scope examples"];
Do[With[{t=trial[ds[c],"positive",If[c===315,2,3]]},
  check[matchQ[c,t] && phase[t["reader"],0]===0 &&
    AllTrue[Join[Range[1,127],{2^255,2^256-1}],phase[t["reader"],#]===known[c,#]&],{"known clock",c}]],
  {c,{315,1494,18015}}];
u=trial[ds[315],"positive",2];
check[!trialQ[315,decode[315],ReplacePart[u,{Key["nodes"]}->13]] &&
  !trialQ[315,decode[315],ReplacePart[u,{Key["reader"],Key["labels"],4}->0]] &&
  !trialQ[315,decode[315],ReplacePart[u,{Key["match"],Key["rotation"]}->1]] &&
  !trialQ[315,decode[315],Append[u,"lower"->{1}]],"changed reader, node count, rotation and minimum"];
v=trial[ds[14031],"moving",3];w=trial[ds[14031],"positive",3];
check[cycleQ[decode[14031],v] && !cycleQ[decode[14031],Append[v,"scope"->"positive"]] &&
  !cycleQ[decode[14031],Append[v,"g"->2]] && !cycleQ[decode[14031],Append[v,"cycle"->{0,3}]] &&
  rejectionQ[decode[14031],w] && !rejectionQ[decode[14031],Append[w,"seeds"->{1}]],
  "an ineligible edge invalidates a cycle witness, and an insufficient seed list fails"];
(* Compare the packed mask calculation to direct labelling on a small example. *)
pairs={#,tick[decode[14031],#]}& /@ w["seeds"];
works[f_,p_] := AnyTrue[Tuples[Range[0,2],2],Function[a,With[{r=<|"next"->f,"labels"->a|>},
  AllTrue[p,advanceQ[3,phase[r,First[#]],phase[r,Last[#]]]&]]]];
check[survivors[pairs,2,3]===Table[Count[shapes[2],f_/;works[f,Take[pairs,j]]],{j,Length[pairs]}] &&
  Last[survivors[pairs,4,3]]===0,"surviving tables after each seed"];

(* Exercise held Dynamic bodies and the buttons without a front end. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,c_,s_,m_,x_:"0",part_:body] := Block[{tab=which,code=c,scope=s,g=m,seed=x,k=0},ReleaseHold[part]];
SetAttributes[testView,HoldFirst];
testView[obj_] := Check[With[{v=obj},Head[v]===Column && FreeQ[v,$Failed] && Head[ToBoxes[v,StandardForm]]=!=Failure],False];
Do[check[testView[show[z,c,s,m]],{z,c,s,m}],{z,Rest[tabs]},{c,codes},{s,Keys[scopes]},{m,moduli}];
Do[check[Check[MemberQ[{String,Column},Head[show[z,315,"positive",2,"68",controls]]],False],
  {"controls",z}],{z,tabs}];
results=show["Results",315,"positive",2];
actions[obj_] := Cases[obj,HoldPattern[Button[_,a_,___]]:>HoldComplete[a],Infinity];
click[act_] := Block[{tab="",code=0,scope="",g=0,seed="",k=9},ReleaseHold[act];{tab,code,scope,g,seed,k}];
buttons=actions[results];
check[Length[buttons]===100 && click[First[buttons]]==={"Evidence",315,"positive",2,"68",0} &&
  click[buttons[[27]]]==={"Evidence",14031,"moving",3,"0",0},"matrix navigation"];
check[click[Last[actions[show["Evidence",1494,"moving",3]]]][[{1,5,6}]]==={"Orbit","11",0} &&
  click[First[actions[show["Evidence",14031,"positive",3]]]][[{1,5,6}]]==={"Orbit","1",0} &&
  click[First[actions[show["Evidence",14031,"moving",3]]]][[{1,5,6}]]==={"Orbit","0",0} &&
  click[Last[actions[show["Orbit",315,"positive",2,"68"]]]][[{1,6}]]==={"Bit scan",5},"evidence and tick navigation"];
grid[obj_] := FirstCase[obj,Grid[h_,___]:>Rest[h],$Failed,Infinity];
check[grid[show["Orbit",1494,"positive",3,"3"]][[1;;2,6;;8]]==={{"Yes",2,0},{"No",0,0}} &&
  grid[show["Orbit",14031,"positive",3]][[1;;2,5]]==={"No","Yes"} &&
  grid[show["Orbit",14031,"moving",3]][[1;;2,5]]==={"Yes","Yes"},"scope and phase displays"];
check[Head[show["Orbit",1494,"moving",3,"2+2"]]===Style &&
  Length[grid[show["Bit scan",315,"positive",2,IntegerString[2^256-1]]]]===258 &&
  Length[grid[show["Bit scan",1494,"moving",3]]]===2,"invalid, full length and empty seeds"];
Print["D2.8 notebook passed both inputs, 100 cells, six clocks, 89 cycles, five bounded exclusions, navigation and tamper checks."];
End[];Exit[0];
