(* Execute the trusted notebook inputs outside the lab directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D29Routes.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D29Routes`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D29RoutesData[reportFile<>".missing"]===$Failed && Head[D29RoutesView[reportFile<>".missing"]]===Column,
  "notebook inputs, formatting and missing report"];
data=D29RoutesData[];ds=AssociationThread[widths,data["cases"]];
check[ds[16]["counts"]==={2327,15005,48203,0} && lower[ds[16],"route"]===84 &&
  lower[ds[16],"clock"]===99 && ds[16]["clock"]["upper"]===100 &&
  AllTrue[Values[ds],cutValues[#,"route"]===cutValues[#,"clock"]&] &&
  Max[cutValues[ds[16],"clock"]]===23 && ds[16]["cuts"][[9]]["clock"]===23,
  "width and cut counts"];
check[trace[6]["path"]==={6,14,2,0} && trace[7]["path"]==={7,1,0} &&
  trace[23]["path"]==={23,57,116,23} && trace[23]["cycle"]===0 &&
  trace[23]["route"]===None && trace[23]["clock"]===None && tick[rows,0]===1,
  "first zero, other cycle and the exempt step"];
check[lowWord[{0,0}]==="ε" && lowWord[{4,1}]==="1000" &&
  highWord[complete[{4,1},3]]==="100011" && seedValue["65535",16]===65535 &&
  AllTrue[{"","0","65536","1+1","-3"},seedValue[#,16]===$Failed&],"fixed lengths and decimal inputs"];
demo=witness[4,example,"route"];
check[demo["h"]===1 && demo["inputs"]==={6,7} &&
  Lookup[demo["traces"],"clock"]==={0,1} && Lookup[demo["traces"],"route"]==={2,1} &&
  !separates[example,2,"route"] && !separates[example,3,"clock"] &&
  inspect[4,example,"route","4"]===$Failed,"worked example and alternative completions"];
check[separates[{{0,0},{1,0}},1,"route"] && !separates[{{0,0},{1,0}},1,"clock"] &&
  separates[{{0,0},{1,1}},1,"clock"] && !separates[{{0,0},{1,1}},1,"route"] &&
  suffix[16,{{0,0},{1,0}},"clock"]===5,"different lengths separate the two questions"];
check[!caseQ[ReplacePart[ds[16],{Key["route"],Key["upper"]}->83]] &&
  !caseQ[ReplacePart[ds[16],{Key["clock"],Key["prefixes"],1}->{2,4}]] &&
  !caseQ[ReplacePart[ds[16],{Key["cuts"],9,Key["route"]}->24]] &&
  !caseQ[ReplacePart[ds[16],{Key["counts"],1}->0]],"changed bounds, prefixes and counts"];

(* Evaluate held controls and follow links in the same notebook output. *)
{controls,body}=Cases[viewer,HoldPattern[Dynamic[u_Module,___]]:>HoldComplete[u],Infinity];
show[z_,n_:16,mode_:"example",single_:False,cut_:2,x_:"",part_:body] :=
  Block[{tab=z,w=n,m=mode,fixed=single,k=cut,i=1,j=2,entry=x,seed=If[x==="","6",x]},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",w=16,k=2,m="",fixed=False,i=1,j=2,entry="",seed=""},
  ReleaseHold[act];{tab,k,m,fixed,seed}];
Do[check[Check[Head[show[z,n,mode]]===Column &&
  MemberQ[{Column,Row,String},Head[show[z,n,mode,False,2,"",controls]]],False],{z,n,mode}],
  {z,tabs},{n,{4,16}},{mode,Keys[modes]}];
Do[check[Check[Head[show["Pair",n,mode,True,cut]]===If[ds[n]["cuts"][[cut+1]][mode]>1,Column,Framed],False],{"cut",n,mode,cut}],
  {n,widths},{mode,Keys[tasks]},{cut,0,n-1}];
links=actions[show["Bounds"]];
check[click[First[links]]==={"Cuts",8,"",False,""} &&
  click[links[[4]]]==={"Pair",2,"clock",False,""} &&
  click[Last[links]]==={"Pair",2,"example",False,""} &&
  click[First[actions[show["Cuts"]]]]==={"Pair",2,"route",True,""} &&
  Last[click[First[actions[show["Pair"]]]]]==="6","cross-tab controls"];
check[Head[show["Pair",4,"example",False,2,"4"]]===Style &&
  Head[show["Orbit",16,"route",False,2,"1+2"]]===Style &&
  FreeQ[show["Pair",16,"clock",True,0],Button] &&
  Check[Block[{tab="Pair",w=16,m="clock",fixed=False,k=8,i=98,j=99,entry="",seed="6"},
    Head[ReleaseHold[body]]===Column],False],"input guards, singleton cut and last pair"];
Print["D2.9 notebook passed both inputs, 13 widths, all cuts, navigation, separating examples and tamper checks."];

(* Replay every pair in every set by appending a common positive h.
   Include only first hits in the two required output classes. *)
fullCheck[] := Module[{observed,sets,num=0},
  observed=Table[With[{a=answers[x]},Which[a["route"]=!=None,a["route"],
    a["cycle"]=!=None,3,True,4]],{x,1,2^Max[widths]-1}];
  Do[check[Lookup[Counts[Take[observed,2^n-1]],Range[4],0]===ds[n]["counts"],{"counts",n}];
    Do[sets=Prepend[cutSet[#,task]& /@ ds[n]["cuts"],ds[n][task]["prefixes"]];
      Do[check[AllTrue[Subsets[vs,{2}],suffix[n,#,task]=!=None&],{"pair",n,task,First[vs]}];
        num+=Binomial[Length[vs],2],{vs,sets}],{task,Keys[tasks]}],{n,widths}];
  Print["Rechecked all "<>ToString[Length[observed]]<>" starting inputs and "<>ToString[num]<>" pairs including repeats."]];
If[MemberQ[Join[$ScriptCommandLine,$CommandLine],"--full"],fullCheck[]];
End[];Exit[0];
