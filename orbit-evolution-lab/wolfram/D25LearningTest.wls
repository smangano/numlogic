(* Exercise the real notebook cells from outside the repository. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D25Learning.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
If[Head[viewer]=!=DynamicModule,Print["Notebook failed to load."];Exit[1]];

Begin["OrbitEvolutionLab`D25Learning`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
src=previous[];d=D25LearningData[snapshot];a=d["runs"];p=d["plan"];
check[AssociationQ[d] && d===raw[snapshot] && Length[a]===144 &&
  D25LearningData[snapshot<>".missing"]===$Failed &&
  Head[D25LearningView[snapshot<>".missing"]]===Column,"report, schedule and missing file"];
names=Flatten[p["groups"]];seedsIn=p["seeds"];cap=p["budget"];
by=GroupBy[a,{#["task"]&,#["seed"]&,#["method"]&},First];
ratio=by["Ratio"][7]["retained"];alt=by["Ratio"][7]["winners"];two=by["Two phases"][6]["cheap"];
fit=SelectFirst[d["models"],#["held"]==={"Ratio"}&];
edge=Last[d["credits"]];example=evidence[edge,src["index"],src["tasks"],src["audit"]];
check[example["ancestor"]===16 && example["first"]===33 && example["task"]==="Ratio" &&
  example["failure"]["before"][[2;;3]]==={1,1} && example["failure"]["bit"]===1 &&
  evidence[Append[edge,"clause"->3],src["index"],src["tasks"],src["audit"]]===$Failed,
  "credit requires a failed ancestor and a real deletion failure"];
bad[field_,value_] := validate[Append[d,field->value],src]===$Failed;
check[bad["runs",Reverse[a]] && bad["plan",Append[p,"seeds"->{0,1,2,3}]] &&
  bad["models",ReplacePart[d["models"],{3,Key["training"]}->{"Ratio"}]] &&
  bad["models",ReplacePart[d["models"],{3,Key["weights"],Key["winners"],2}->777]] &&
  !summaryQ[a,ReplacePart[d["summary"],{Key["retained"],Key["wins"]}->-1]],
  "altered schedule, exclusion, weights and totals"];
votes=ratio["votes"];
check[votesQ[ratio,fit] && Last[votes]==={79,73,39,39,73,743,649} &&
  !votesQ[Append[ratio,"votes"->Most[votes]],fit] &&
  !votesQ[Append[ratio,"votes"->ReplacePart[votes,{-1,4}->73]],fit] &&
  !votesQ[Append[ratio,"votes"->ReplacePart[votes,{-1,6}->744]],fit],
  "slot, contenders, default, chosen parent and learned score"];
check[First[Select[MapThread[List,{votes,alt["votes"]}],#[[1,5]]=!=#[[2,5]]&]][[All,{1,5}]]==={{33,15},{33,8}} &&
  fit["weights"]["winners"][[2]]===-78 && fit["weights"]["retained"][[2]]===11,"first difference"];
check[two["first"]===46 && two["log"][[46]]["parents"]==={32} && two["winner"]["clauses"]===
  {{-1,-1,1,0,0,1},{1,1,-1,0,2,0}},"Two phases demonstration"];

(* Inspect the dynamic body with explicit choices. Keep links inside the prefix. *)
body=FirstCase[viewer,HoldPattern[Dynamic[m_Module,___]]:>HoldComplete[m],$Failed,Infinity];
show[t_,r_,n_,i_] := Block[{target=r["task"],seed=r["seed"],method=r["method"],budget=n,selected=i,
    tab=t,slot=i,ref=7},ReleaseHold[body]];
rows[x_] := Rest[FirstCase[x,Grid[g_,___]:>g,$Failed,Infinity]];
Do[check[Check[Head[show[t,r,n,Min[n,Length[r["log"]]]]]===Column,False],{t,r["task"],n}],
  {r,{ratio,two,by["Plain"][4]["random"]}},{n,{1,cap}},{t,tabs}];
Do[check[rows[show["Comparison",ratio,n,1]][[All,2]]===Table[
  With[{group=Select[a,#["method"]===m&]},
    fraction[Count[Lookup[group,"first"],z_Integer/;z<=n],Length[group]]],{m,Keys[methods]}],{"budget",n}],
  {n,{1,32,46,78,79,cap}}];
q=rows[show["Pairs",ratio,cap,1]];controls=DeleteCases[Keys[methods],"retained"];
check[q[[All,2]]===(Length[d["summary"][#]["retained_only"]]& /@ controls) &&
  q[[All,4]]===(Length[d["summary"][#]["comparison_only"]]& /@ controls) &&
  AllTrue[q,Total[Rest[#]]===Length[names] Length[seedsIn]&],"paired outcomes"];
check[rows[show["Decisions",ratio,cap,79]][[All,4]]==={743,649} &&
  FreeQ[show["Decisions",ratio,78,79],"#79"] && FreeQ[show["Lineage",ratio,1,79],"#2"] &&
  !FreeQ[show["Earlier failures",ratio,cap,1],"Excluded from this target's training history. Choose a target outside this group to include it."] &&
  !FreeQ[show["Earlier failures",two,cap,1],"Included in this target's training history."],
  "vote breakdown, prefixes and credit eligibility"];

pickAction=FirstCase[show["Comparison",two,cap,1],
  HoldPattern[Button[Style[46,___],act_,___]]:>HoldComplete[act],$Failed,Infinity];
goAction=FirstCase[show["Decisions",ratio,cap,79],
  HoldPattern[Button[Style["#73",___],act_,___]]:>HoldComplete[act],$Failed,Infinity];
voteAction=FirstCase[show["Lineage",ratio,cap,79],
  HoldPattern[Button["This decision",act_,___]]:>HoldComplete[act],$Failed,Infinity];
check[Block[{target="",seed=-1,method="",selected=1,budget=cap,slot=1,tab="Comparison"},
  ReleaseHold[pickAction];{target,seed,method,selected,tab}==={"Two phases",6,"cheap",46,"Lineage"}] &&
  Block[{tab="Decisions",selected=1},ReleaseHold[goAction];{selected,tab}==={73,"Lineage"}] &&
  Block[{tab="Lineage",slot=1},ReleaseHold[voteAction];{slot,tab}==={79,"Decisions"}],
  "follow proposal, parent and decision buttons"];
Print["D2.5 notebook passed both cells, ",Length[a]," runs, ",Length[d["credits"]],
  " earlier links, models, decisions and navigation."];
End[];Exit[0];
