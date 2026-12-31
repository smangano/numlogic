(* Execute both actual notebook cells from another current directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D222bSplits.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D222bSplits`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{a=q},Head[a]===Column && Head[ToBoxes[a,StandardForm]]===TagBox],False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D222bSplitsData[reportFile<>".missing"]===$Failed && D222bSplitsData[FileNameJoin[{testHere,"D222bSplits.wl"}]]===$Failed &&
  renders[D222bSplitsView[reportFile<>".missing"]],"input cells and file checks"];
d=D222bSplitsData[];cs=Values[d["cases"]];
check[Keys[d["cases"]]===ids && Length[Union[Lookup[cs,"family"]]]===6 &&
  Length[Flatten[Lookup[cs,"runs"]]]===48,"fixed public tasks"];
check[projection[{0,0},{1,0,0,1}]==={0,0} && projection[{0,0},{0,0,1,1}]===$Failed &&
  projection[{1,1,0,0},{1,2,2,0,0,0}]===$Failed,"self-loops, unreachable and inconsistent clones"];
check[visits[{0,0},0]==={0,0,1} && visits[{1,0,0,0},2]==={1,0,0,1,1,0},"empty word and low digit first"];
check[seed["000"]===0 && seed["1+1"]===$Failed,"inert start"];
before=First /@ decode[315];known={1,2,3,0,4,4,1,0,3,2};two={{4,9,1},{5,12,1}};
check[totals[before,two]==={1,0,0,1,0,0,0,0,0} && excluded[totals[before,two]] &&
  !excluded[totals[known,two]] && AllTrue[two,!excluded[totals[before,{#}]]&],"315 joint obstruction"];

body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],Infinity];
show[t_,id_:315,name_:"Width only",x_:"4",part_:body] :=
  Block[{tab=t,code=id,k=name,m=name,input=x,n=8,j=1},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=0,input="",k="",j=-1},ReleaseHold[act];{tab,code,input,k,j}];
check[Length[controls]===2 && body=!=$Failed,"held navigation"];
check[renders[show["Comparison"]] && click[First[actions[show["Comparison"]]]]==={"Runs",315,"","Width only",0},
  "open a machine"];
check[Table[#["code"]& /@ Select[cs,won[trial[#,method]]&],{method,Keys[methods]}]===
  {{315,28706},{315,28706},{},{28706}} &&
  Cases[show["Comparison"],{"Families",__},Infinity]==={{"Families",1,1,0,1}},"coverage and distinct families"];
sample=d["cases"][40338];z=pairs[sample];
check[z==={{7,13,1},{10,14,1}} && totals[sample["example"]["before"],z]==={0,0,0,0,0,1,0,0,0} &&
  totals[sample["example"]["after"],z]==={0,0,0,0,0,0,0,1,0,0,1,-1},"40338 worked example"];
nextPairs={#,Last[orbit[sample["rows"],#,2]],1}& /@ {1,7,10,13};
gain=totals[sample["example"]["after"],nextPairs];
check[sample["example"]["gap"]===2 && nextPairs[[All,2]]==={5,13,14,21} &&
  gain==={0,1,1,0,0,1,1,0,0,0,0,0} && excluded[gain] &&
  Total[Length[bits[#[[2]]]]-Length[bits[#[[1]]]]& /@ nextPairs]===4,
  "40338 second obstruction after the split"];
check[renders[show["Orbit",315,"Width only","bad"]] &&
  renders[splitView[Join[First[cs],<|"example"->Null|>],None]],"invalid start and missing example"];
Do[
  id=r["code"];e=r["example"];
  Do[check[renders[show["By size",id,name]],{id,name,"by size"}],{name,Keys[allRuns[r]]}];
  Do[check[renders[show[t,id]],{id,t}];
    Do[check[Check[ToBoxes[show[t,id,"Width only","4",part],StandardForm];True,False],
      {id,t,"controls"}],{part,controls}],{t,Rest[tabs]}];
  If[e=!=Null,
    {f,h,p}=Lookup[e,{"before","after","projection"}];z=pairs[r];
    check[!exampleQ[Join[r,<|"example"->Join[e,<|"projection"->{}|>]|>]],{id,"wrong projection"}];
    check[click[First[actions[show["Split",id]]]]==={"Trace split",0,ToString[z[[1,1]]],"",0},
      {id,"navigate from weighted row"}];
    check[First[click[First[actions[show["Trace split",id]]]]]==="Orbit",{id,"trace to orbit"}];
    Do[check[p[[1+statePath[h,x]]]===statePath[f,x] &&
      renders[show["Trace split",id,"Width only",ToString[x]]],{id,"projection on words",x}],
      {x,Union[Flatten[z[[All,{1,2}]]],{0,999999999999}]}];
    Do[check[columns[f,totals[f,z],s]===Total[columns[h,totals[h,z],#]& /@ copies[p,s]],
      {id,"folded count",s}],{s,0,size[f]-1}]];
  Do[check[renders[show["Orbit",id,m,"0"]] && renders[show["Orbit",id,m,"999999999999"]],{id,"orbit",m}];
    a=choices[r][m];
    If[a=!=Null,
      check[MemberQ[click /@ actions[show["Runs",id]],{"Orbit",0,"",m,0}],{id,"proof navigation",m}];
      Do[v=OrbitEvolutionLab`D222Baseline`Private`trace[r["rows"],a,x,8];
        check[AllTrue[v,#[[3]]<=#[[4]]<=#[[5]]&] &&
          Max[Drop[v[[All,4]],a["gap"]]-Drop[v[[All,4]],-a["gap"]]]<=0,{id,m,"stride",x}],
        {x,Join[Range[0,31],{999999999999}]}]],{m,Keys[choices[r]]}],
  {r,cs}];
Print[StringTemplate["D2.22b passed both notebook cells, six panels, `` tasks, `` saved splits and `` prices."][
  Length[cs],Count[Lookup[cs,"example"],_Association],Total[(Length[choices[#]]-1)& /@ cs]]];
End[];
Exit[0];
