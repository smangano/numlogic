(* Evaluate the trusted input cells after leaving the checkout. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D212Directions.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D212Directions`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D212DirectionsData[reportFile<>".missing"]===$Failed && Head[D212DirectionsView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
data=D212DirectionsData[];ds=AssociationThread[widths,data["cases"]];
ref=OrbitEvolutionLab`D29Routes`D29RoutesData[]["cases"];
check[AllTrue[ref,Function[d,With[{c=ds[d["width"]]},c["counts"]===d["counts"] &&
  digest[c["nonempty"]["low"]]===digest[KeyTake[d,{"route","clock","cuts"}]]]]],"D2.9 control"];
check[Table[With[{b=ds[16][s][r]}, {lower[b,t],b[t]["upper"]}],
  {s,Keys[modes]},{r,Keys[dirs]},{t,Keys[tasks]}]===
  {{{{85,85},{100,100}},{{66,135},{114,225}}},{{{84,84},{99,100}},{{68,130},{112,205}}}} &&
  !FreeQ[inherited[ds[16],"route"],68],"matched intervals and the retained 68-state witness"];
check[!caseQ[ReplacePart[ds[16],{Key["full"],Key["high"],Key["clock"],Key["prefixes"],1}->{3,1}]] &&
  !caseQ[ReplacePart[ds[16],{Key["full"],Key["low"],Key["cuts"],17,Key["k"]}->15]],
  "noncanonical high prefix and altered cut"];
demo={{1,1},{2,2}};
check[inspect[4,{{2,2},{2,3}},"nonempty","low","route",""]["inputs"]==={6,7} &&
  inspect[4,demo,"full","high","route",""]["inputs"]==={1,2} &&
  inspect[4,demo,"nonempty","high","route",""]["inputs"]==={3,5} &&
  inspect[4,demo,"full","high","route","01"]["inputs"]==={5,9} &&
  inspect[4,demo,"full","high","route","00"]["inputs"]==={4,8} &&
  inspect[4,demo,"full","low","route","01"]["inputs"]==={5,10},"orientations and padding"];
check[Table[partial[{3,1},q,"high"],{q,0,3}]==={{0,0},{1,0},{2,0},{3,1}} &&
  Table[partial[{3,1},q,"low"],{q,0,3}]==={{0,0},{1,1},{2,1},{3,1}},"suffix bit steps"];
check[word[{0,0},"high"]==="ε" && word[{3,1},"high"]==="001" && word[{3,1},"low"]==="100" &&
  manual[4,demo,"full","low","ε"]==={0,0} && manual[4,demo,"nonempty","low","ε"]===$Failed &&
  manual[4,{{0,0},{1,1}},"full","high","01"]===$Failed &&
  manual[4,{{1,0},{1,1}},"full","low","ε"]===$Failed &&
  AllTrue[{"0","10","1+1","111"},manual[4,demo,"full","low",#]===$Failed&],
  "canonical words, width and suffix policy"];

{controls,body}=Cases[viewer,HoldPattern[Dynamic[u_Module,___]]:>HoldComplete[u],Infinity];
show[z_,n_:16,s_:"full",r_:"low",task_:"route",single_:False,cut_:2,part_:body] :=
  Block[{tab=z,w=n,mode=s,dir=r,m=task,fixed=single,k=cut,i=1,j=2,entry="",seed="6"},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",dir="",fixed=False,k=1,i=1,j=2,entry="",seed=""},
  ReleaseHold[act];{tab,dir,fixed,k,seed}];
Do[check[Check[Head[show[z,n,s,r,task]]===Column &&
  MemberQ[{Column,Row,String},Head[show[z,n,s,r,task,False,2,controls]]],False],{z,n,s,r,task}],
  {z,tabs},{n,{4,16}},{s,Keys[modes]},{r,Keys[dirs]},{task,Keys[tasks]}];
Do[check[Check[Head[show["Pair",n,s,r,task,True,cut]]===
  If[ds[n][s][r]["cuts"][[cut+1]][task]===1,Framed,Column],False],{"cut",n,s,r,task,cut}],
  {n,widths},{s,Keys[modes]},{r,Keys[dirs]},{task,Keys[tasks]},{cut,0,lastCut[n,s]}];
check[First[click[First[actions[show["Bounds"]]]]]==="Cuts" &&
  Take[click[Last[actions[show["Bounds"]]]],3]==={"Pair","high",False} &&
  Take[click[Last[actions[show["Cuts",16,"full","high","clock",True,16]]]],3]==={"Pair","high",True} &&
  First[click[First[actions[show["Pair"]]]]]==="Orbit","navigation callbacks"];
Print["D2.12 passed both directions, suffix policies, tasks, all cuts and navigation."];

fullCheck[] := Module[{observed,src,sets,num=0},
  observed=Table[With[{a=answers[x]},Which[a["route"]=!=None,a["route"],a["cycle"]=!=None,3,True,4]],
    {x,1,2^Max[widths]-1}];
  Do[check[Lookup[Counts[Take[observed,2^n-1]],Range[4],0]===ds[n]["counts"],{"counts",n}];
    Do[src=ds[n][s][r];sets=Prepend[cutSet[#,task]& /@ src["cuts"],src[task]["prefixes"]];
      Do[check[AllTrue[Subsets[vs,{2}],suffix[n,#,s,r,task]=!=None&],{"pair",n,s,r,task,First[vs]}];
        num+=Binomial[Length[vs],2],{vs,sets}],{s,Keys[modes]},{r,Keys[dirs]},{task,Keys[tasks]}],{n,widths}];
  Print["Checked "<>ToString[Length[observed]]<>" starts and "<>ToString[num]<>" pairs including repeats."]];
If[MemberQ[Join[$ScriptCommandLine,$CommandLine],"--full"],fullCheck[]];
End[];Exit[0];
