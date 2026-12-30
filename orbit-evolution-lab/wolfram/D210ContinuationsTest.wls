(* Load both trusted notebook inputs outside the checkout. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D210Continuations.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D210Continuations`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D210ContinuationsData[reportFile<>".missing"]===$Failed && Head[D210ContinuationsView[reportFile<>".missing"]]===Column,
  "notebook inputs, boxes and missing report"];
data=D210ContinuationsData[];ds=AssociationThread[widths,data["cases"]];
sets=mixedSets[OrbitEvolutionLab`D29Routes`D29RoutesData[]];

check[usageRow[ds[16],"route",1]==={1,600,7} && usageRow[ds[16],"clock",1]==={1,1071,10} &&
  usedAt[ds,"route",1]===widths && core /@ {1,2,4,8,24}==={1,1,1,1,3} &&
  !reportQ[ReplacePart[data,{Key["cases"],13,Key["route"],Key["reused"]}->112]] &&
  !reportQ[ReplacePart[data,{Key["cases"],13,Key["clock"],Key["first"],1,3}->1100]] &&
  !reportQ[ReplacePart[data,{Key["cases"],13,Key["zeros"],1,3}->-1]],"summary and tampered records"];
check[zeroRow[ds[16],0,6]==={0,6,90,26,9} && zeroRow[ds[16],0,12]==={0,12,3,2,1} &&
  zeroRow[ds[16],6,12]==={6,12,1,0,0} && zeroDefault[zeroRow[ds[16],6,12],16]===9 &&
  zeroDefault[zeroRow[ds[4],0,3],4]===1 && !separates[zeroPair[6,12],9,"route"] &&
  AllTrue[Keys[tasks],separates[zeroPair[0,6],9,#] && separates[zeroPair[0,12],1,#]&],
  "empty, six and twelve zeros"];
check[lift[6]["chain"]==={9,27,45,119,17,51,85} && lift[6]["starts"]==={5440,348160} &&
  AllTrue[positions,Function[t,With[{a=lift[t]},a["routes"]==={1,2} && DuplicateFreeQ[a["phases"]] &&
    a["steps"]===2 Ceiling[t/2] && a["paths"][[All,a["steps"]+1]]==={9,576} &&
    a["high"] 2^{t,t+6}===a["starts"] && (Drop[#,a["steps"]]& /@ a["paths"])===lift[0]["paths"] &&
    (EvenQ[t] || (lift[t+1]["starts"]===a["starts"] && 2 lift[t+1]["high"]===a["high"])) &&
    Check[Head[liftView[t]]===Column && FreeQ[ToBoxes[liftView[t]],$Failed],False]]]],"fixed-gap paths"];
Do[With[{ps=group[sets[mode][n],n,mode,u,False],r=usageRow[ds[n],mode,u]},
  check[Length[ps]===r[[2]] && Count[ps,{_,0}]===Last[r] &&
    AllTrue[ps,separates[First[#],u,mode] && (Last[#]===0 ||
      (Last[#]>u && separates[First[#],Last[#],mode]))&],{"actual pairs",n,mode,u}]],
  {n,{4,16}},{mode,Keys[tasks]},{u,{1,Last[endings[ds[n],mode]]}}];
check[First[group[sets["route"][16],16,"route",1,False]]==={{{0,0},{1,0}},3} &&
  Length[group[sets["route"][16],16,"route",1,True]]===7,"first route pair and forced pairs"];

(* Exercise the held controls and the navigation callbacks in the notebook. *)
{controls,body}=Cases[viewer,HoldPattern[Dynamic[u_Module,___]]:>HoldComplete[u],Infinity];
show[z_,n_:16,mode_:"route",u_:1,forced_:False,idx_:1,s_:"",part_:body] :=
  Block[{tab=z,w=n,m=mode,h=u,only=forced,i=idx,k=0,j=Min[n-1,6],entry=s,seed=If[s==="","9",s],pos=6},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",w=16,m="route",h=1,only=False,i=1,k=0,j=6,entry="",seed="",pos=6},
  ReleaseHold[act];{tab,w,h,only,k,j,seed}];
Do[check[Check[Head[show[z,n,mode]]===Column &&
  MemberQ[{Column,Row,String},Head[show[z,n,mode,1,False,1,"",controls]]],False],{z,n,mode}],
  {z,tabs},{n,{4,16}},{mode,Keys[tasks]}];
check[click[Last[actions[show["Recurrence"]]]]==={"Pair",16,1,True,0,6,"9"} &&
  click[First[actions[show["Endings",4]]]]==={"Pair",4,1,False,0,3,"9"} &&
  Last[click[Last[actions[show["Zero prefixes"]]]]]==="576" &&
  Last[click[First[actions[show["Pair"]]]]]==="1" &&
  click[Last[actions[show["Zero prefixes",16,"route",1,False,1,"",controls]]]][[{5,6}]]==={6,12},
  "recurrence, ending, prefix and path links"];
check[Head[show["Orbit",16,"route",1,False,1,"65536"]]===Style &&
  FreeQ[show["Pair",4,"route",1,False,1,"1+1"],Button] &&
  FreeQ[show["Zero prefixes",16,"route",1,False,1,"1024"],Button] &&
  Length[actions[show["Pair",16,"route",1,True,7]]]===2 &&
  Length[actions[show["Pair",16,"clock",1,False,1071]]]===2,"input limits and final pairs"];
Print["D2.10 notebook passed all six views, navigation, tamper checks, alternative endings and all thirteen positions."];

(* Verify the full panel with D2.9's scanner. Recount intersections
   independently of the display's stop-at-next-alternative strategy. *)
audit[] := Module[{total=0,zeros=0,profiles,words,counts,forced,zs,a,b,d,summary,previous},
  Do[
    Do[
      profiles=profile[n,#,task]& /@ sets[task][n];
      words=different@@#& /@ Subsets[profiles,{2}];
      check[FreeQ[words,0],{"missing distinction",n,task}];
      counts=Counts[firstH /@ words];
      forced=Counts[firstH /@ Select[words,BitAnd[#, #-1]===0&]];
      summary={#,counts[#],Lookup[forced,#,0]}& /@ Sort[Keys[counts]];
      previous=If[n===4,{},endings[ds[n-1],task]];
      check[ds[n][task]["pairs"]===Length[words] && ds[n][task]["first"]===summary &&
        ds[n][task]["cores"]===Length[DeleteDuplicates[core /@ Keys[counts]]] &&
        ds[n][task]["reused"]===Length[Intersection[Keys[counts],previous]],{"mixed",n,task}];
      total+=Length[words],{task,Keys[tasks]}];
    profiles=Table[profile[n,{k,0},"route"],{k,0,n-1}];
    zs=Table[{a,b}=profiles[[p+1]];d=different[a,b];
      Join[p,{DigitCount[both[a,b],2,1],DigitCount[d,2,1],firstH[d]}],{p,Subsets[Range[0,n-1],{2}]}];
    check[zs===ds[n]["zeros"],{"zero prefixes",n}];
    zeros+=Length[zs],{n,widths}];
  Print["Replayed "<>ToString[total]<>" mixed pairs and "<>ToString[zeros]<>" zero-prefix pairs across 13 widths."]];
If[MemberQ[Join[$ScriptCommandLine,$CommandLine],"--full"],audit[]];
End[];Exit[0];
