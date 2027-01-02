(* Only the two trusted notebook inputs are evaluated. All archived text stays inert. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"FinderTrial.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`FinderTrial`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{obj=q},Head[obj]===Column && Head[ToBoxes[obj,StandardForm]]===TagBox],False];
data=FinderTrialData[];
check[validQ[data] && Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,
  "local files and notebook inputs"];
agents=data["agents"];items=data["archive"];
check[Block[{resultsSHA="wrong"},FinderTrialData[]===$Failed] && renders[panel[$Failed]] &&
  read["missing.txt",resultsSHA]===$Failed && read["prompt.txt",resultsSHA]===$Failed &&
  read["F1-1.txt",First[First[agents]["drafts"]]["sha256"],1]===$Failed,"missing, altered and truncated files"];
check[!validQ[ReplacePart[data,"credit"->True]] && !validQ[ReplacePart[data,"spent"->1]] &&
  !validQ[ReplacePart[data,{"agents",2,"id"}->"F1"]] &&
  !validQ[ReplacePart[data,{"agents",1,"panel",1,"code"}->14247]] &&
  !validQ[ReplacePart[data,{"agents",1,"control","code"}->First[codes]]] &&
  !validQ[ReplacePart[data,{"reference","status"}->"resource"]],"separate panel, control and supplied reference"];

body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{_,_}]]:>HoldComplete[z],$Failed,Infinity];
check[body=!=$Failed,"tab navigation"];
times=reviewTimes[];
show[t_,k_:1] := Block[{matrix=original[data],positive=control[data],followup=review[data,times],archive=items,tab=t,idx=k},ReleaseHold[body]];
p=show["Original panel"];c=show["Positive control"];
check[renders[p] && renders[c] && p===original[data] && c===control[data] &&
  FreeQ[p,14247|"Claude’s compressed witness"] && !FreeQ[c,"Claude’s compressed witness"] &&
  !FreeQ[c,136] && !FreeQ[c,237] && !FreeQ[c,2261],"distinct displays and compressed witness"];
check[Count[c,"Passed",Infinity]===2 && Count[c,"Evidence limit",Infinity]===2 &&
  Count[c,"Search limit",Infinity]===1 && Count[c,"Kernel verified",Infinity]===1 &&
  AllTrue[{322,583,4115,336,605,4576},!FreeQ[c,#]&],"finite checks and memory stops"];
check[times==={{52,48},{57,50}} && MemberQ[tabs,"Higher-memory replay"],"pinned Linux replay timings"];
later=show["Higher-memory replay"];
check[renders[later] && later===review[data,times] &&
  Cases[later,Grid[g_,___]:>Rest[g],Infinity]===
    {{{Style["F1",Bold,navy],322,accepted[52],accepted[48]},
      {Style["F2",Bold,navy],336,accepted[57],accepted[50]}}} &&
  FreeQ[later,"F3"|"Kernel verified"] && FreeQ[{p,c},accepted[52]|accepted[57]] &&
  data["credit"]===False && Lookup[Lookup[agents,"control"],"status"]===ConstantArray["resource",3],
  "separate follow-up with unchanged original scores"];
check[Block[{reviewSHA="wrong"},reviewTimes[]===$Failed && FinderTrialData[]===data] &&
  Block[{reviewFolder=$TemporaryDirectory},reviewTimes[]===$Failed] && renders[review[data,$Failed]] &&
  FreeQ[review[data,$Failed],_Grid],"missing or altered replay log only disables its tab"];
grids=Cases[p,Grid[g_,___]:>g,Infinity];
check[Length[grids]===2 && Dimensions[Last[grids],2]==={14,4} &&
  AllTrue[agents,usable] && (Length[#["drafts"]]& /@ agents)==={1,1,1},"13 machines and first-draft smoke passes"];
Do[With[{a=agents[[j]]},
  check[summary[a][[2;;3]]==={1,0} && summary[a][[7]]===
    Count[Lookup[Select[a["panel"],#["stage"]==="search"&],"status"],"resource"] && summary[a][[5;;6]]===
    {Count[Lookup[a["panel"],"status"],"miss"],Count[Lookup[a["panel"],"stage"],"evidence"]},
    {a["id"],"panel counts exclude control"}];
  Do[check[grids[[2,i+1,j+1]]===cell[a["panel"][[i]]],{a["id"],codes[[i]],"panel cell"}],{i,Length[codes]}]],
  {j,Length[ids]}];

(* A finite pass can coexist with a replay timeout. Keep search limits distinct. *)
example=<|"stage"->"evidence","status"->"resource","rows"->1,"integers"->2,
  "states"->1,"finite"->True,"data"->{{0,0}}|>;
check[caseQ[example,True] && !FreeQ[cell[example],"Evidence limit"] &&
  FreeQ[cell[example],"Kernel verified"] && !caseQ[ReplacePart[example,"integers"->1],True] &&
  !caseQ[ReplacePart[example,{"status"->"proved","finite"->False}],True] &&
  !FreeQ[outcome[<|"stage"->"search","status"->"resource"|>],"Search limit"] &&
  !FreeQ[outcome[<|"stage"->"evidence","status"->"rejected"|>],"Data rejected"],"diagnostics and outcomes"];
check[Lookup[items,"label"]==={"Prompt","F1 · draft","F2 · draft","F3 · draft"},"saved text labels"];
Do[With[{card=show["Saved text",j],s=items[[j]]["text"]},
  check[renders[card] && !FreeQ[card,s] && !FreeQ[card,Scrollbars->True] &&
    Count[card,_SetterBar,Infinity]===1 && FreeQ[saved[items[[j]]],_Button|_Dynamic] &&
    StringEndsQ[s,"\n"] && If[j===1,True,Length[ToCharacterCode[s,"UTF8"]]===First[agents[[j-1]]["drafts"]]["bytes"]],
    {j,"inert UTF-8 archive including terminal newline"}]],{j,Length[items]}];
Print["Finder trial passed the notebook inputs, 39 panel outcomes, original control, separate Linux replay and four saved texts."];
End[];
Exit[0];
