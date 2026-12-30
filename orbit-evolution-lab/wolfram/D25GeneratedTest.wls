(* Pass --lower alone to recheck every saved lower certificate, or
   --lower followed by an alternate local population path. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
args=If[$ScriptCommandLine==={},$CommandLine,$ScriptCommandLine];
lowerOnly=MemberQ[args,"--lower"];
testFile=If[lowerOnly && Last[args]=!="--lower",ExpandFileName[Last[args]],Automatic];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D25Generated.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];

Begin["OrbitEvolutionLab`D25Generated`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
corpus=raw[If[testFile===Automatic,populationFile,testFile]];
check[AssociationQ[corpus] && corpus["format"]==="oel.d25b.corpus.v1" &&
  MatchQ[corpus["cases"],{__Association}] && AllTrue[corpus["cases"],caseQ],"population"];
cases=corpus["cases"];
check[Length[helpers]===16 && Length[vectors]===50 && Length[samples]===31 &&
  Length[grid]===132,"grammar and finite sample sizes"];
checkLower[c_] := Module[{t=c["task"],k=c["size"],l=c["lower"],bad,attempts},
  bad=badStates[t];
  check[Length[bad]===l["bad"] && First[bad]===c["failure"],{"forced states",machineID[c]}];
  attempts=separator[t,k,#,bad]& /@ If[k===1,Take[helpers,1],helpers];
  check[Min[Lookup[attempts,"missed"]]===l["closest"] && Min[Lookup[attempts,"missed"]]>0 &&
    AllTrue[attempts,Function[x,With[{h=x["trial"],p=x["point"]},
      Length[h["clauses"]]<k && holds[h,p] &&
        !goal[Fold[next[t,h,#1,#2]&,p,x["word"]]]]]],{"lower certificate",machineID[c]}]];
If[lowerOnly,
  Print["Population digest    ",digest[corpus]];
  Do[checkLower[cases[[j]]];If[Mod[j,120]===0,Print["Checked    ",j]],{j,Length[cases]}];
  Print["Wolfram verified all ",Length[cases]," lower certificates."];Exit[0]];
End[];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D25Generated`Private`"];
check[Head[viewer]===DynamicModule,"the second notebook cell"];
result=raw[reportFile];
plan=corpus["plan"];
check[validation[corpus,result] && D25GeneratedData[populationFile<>".missing",reportFile]===$Failed &&
  Head[D25GeneratedView[populationFile,reportFile<>".missing"]]===Column,"recorded comparison and missing files"];
testRuns=result["runs"];trainRuns=result["training"];nCap=plan["budget"];
entries=AssociationThread[machineID /@ cases,cases];
check[Length[cases]===2160 && Length[testRuns]===4320 && Length[trainRuns]===5400 &&
  FreeQ[Intersection[Union[Lookup[testRuns,"task"]],Union[Lookup[trainRuns,"task"]]],_String],"split and sizes"];
check[!caseQ[Append[First[cases],"split"->"test"]] &&
  !caseQ[Append[First[cases],"failure"->{0,0,0,{}}]] &&
  !modelQ[ReplacePart[result["model"],{Key["weights"],Key["winners"],1}->1001],result["features"]] &&
  !summaryQ[testRuns,ReplacePart[result["summary"],{Key["cheap"],Key["wins"]}->-1],nCap] &&
  !validation[corpus,Append[result,"corpus_id"->""]] &&
  !validation[corpus,Append[result,"training_id"->""]],"edited inputs"];
check[!scheduleQ[ReplacePart[testRuns,{1,Key["seed"]}->-1],entries,"test",Keys[methods],plan,2] &&
  !scheduleQ[ReplacePart[testRuns,2->First[testRuns]],entries,"test",Keys[methods],plan,2],
  "unmatched schedules"];
Scan[checkLower,Lookup[entries,{"M0002","M0722","M1302","M1441","M2019"}]];
focusCase=entries["M1441"];tt=focusCase["task"];
pair=separator[tt,3,First[helpers],badStates[tt]];
check[pair["missed"]===4 && pair["point"]==={1,1,3,0} && pair["word"]==={1,0} &&
  Fold[next[tt,pair["trial"],#1,#2]&,pair["point"],pair["word"]]==={0,-3,-4,-1} &&
  !holds[focusCase["reference"],pair["point"]] &&
  Last[trace[tt,focusCase["reference"],{0,1}]]==={1,1,5,0},"M1441 walkthrough"];
demo=entries["M2019"];t=demo["task"];
near=separator[t,3,First[helpers],badStates[t]];
check[near["missed"]===1 && near["point"]==={0,1,2,-1} && near["word"]==={1} &&
  next[t,near["trial"],near["point"],1]==={1,2,-1,-1} &&
  !holds[demo["reference"],near["point"]] &&
  trace[t,demo["reference"],{0,1}]==={{0,2,3,0},{0,1,4,-1},{1,2,3,0}},"M2019 walkthrough"];
check[Head[wordView[t,demo["reference"],"0101"]]===Column &&
  Head[wordView[t,demo["reference"],"2 + 1"]]===Style &&
  Head[wordView[t,demo["reference"],StringRepeat["1",33]]]===Style,"literal bits only"];

(* Inspect the Dynamic body with explicit selections and follow its callbacks. *)
body=FirstCase[viewer,HoldPattern[Dynamic[m_Module,___]]:>HoldComplete[m],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,name_,n_,size_:0,part_:body] := Block[{target=name,split=entries[name]["split"],method="guided",
    replica=1,budget=n,tab=which,level=size,k=entries[name]["size"],cap=nCap},ReleaseHold[part]];
rows[x_] := Rest[FirstCase[x,Grid[g_,___]:>g,$Failed,Infinity]];
Do[check[Check[Head[show[z,id,n]]===Column && Head[show[z,id,n,0,controls]]===Column,False],
   {z,id,n}],{z,tabs},{id,{"M0001","M2019"}},{n,{1,nCap}}];
Do[
  shown=rows[show["Comparison","M2019",n]];
  check[shown[[All,2]]===Table[With[{rs=Select[testRuns,#["method"]===m&]},
    fraction[Count[Lookup[rs,"first"],i_Integer/;i<=n],Length[rs]]],{m,Keys[methods]}],{"run totals",n}];
  check[shown[[All,7]]===Table[Length[Union[Lookup[
    Select[testRuns,#["method"]===m && winQ[#,n]&],"task",{}]]],{m,Keys[methods]}],{"target totals",n}];
  check[rows[show["Coverage","M2019",n]][[All,2]]===(fraction[#,360]& /@ shown[[All,7]]) &&
    !FreeQ[show["Coverage","M2019",n],_Graphics],{"coverage curve",n}],{n,{1,11,12,30,nCap}}];
Do[totals=If[s===0,result["summary"],result["strata"][ToString[s]]];
  paired=rows[show["Pairs","M2019",nCap,s]];
  check[paired[[All,{2,4}]]===Table[Lookup[totals[m],{"method_only","guided_only"}],
    {m,DeleteCases[Keys[methods],"guided"]}],{"paired gains and losses",s}];
  check[rows[show["Coverage","M2019",nCap,s]][[All,2]]===
    Table[fraction[totals[m]["tasks"],If[s===0,360,120]],{m,Keys[methods]}],{"coverage by size",s}],{s,0,3}];
activate[x_] := With[{held=FirstCase[x,HoldPattern[Button[_,action_,___]]:>HoldComplete[action],$Failed,Infinity]},
  Block[{tab="",target="",split="",method="",replica=0,k=0},
    ReleaseHold[held];{tab,target,split,method,replica,k}]];
checkCoverage[n_,s_,distinct_,exclusive_] := Module[{view=show["Coverage","M2019",n,s],rs,example,out,wins},
  rs=rows[view];
  check[rs[[All,3]]===exclusive &&
    !FreeQ[view,Row[{"Distinct machines proved     •     ",distinct,___}]],{"exclusive coverage",n,s}];
  Do[example=rs[[i,4]];
    If[exclusive[[i]]===0,check[FreeQ[example,_Button],{"no exclusive example",n,s,i}],
      out=activate[{example}];
      wins=Select[testRuns,#["task"]===out[[2]] && winQ[#,n]&];
      check[First[out]==="Machine" && out[[3]]==="test" && out[[4]]===Keys[methods][[i]] &&
        (s===0 || out[[6]]===s) && Union[Lookup[wins,"method"]]==={out[[4]]} &&
        MemberQ[Lookup[wins,"replica"],out[[5]]],{"exclusive example",n,s,i}]],
    {i,Length[methods]}]];
checkCoverage[1,0,0,{0,0,0,0,0,0}];
checkCoverage[12,0,7,{3,0,0,0,0,0}];
checkCoverage[30,0,43,{15,3,0,0,1,0}];
checkCoverage[nCap,0,103,{13,5,4,0,3,0}];
checkCoverage[nCap,1,90,{12,3,3,0,3,0}];
checkCoverage[nCap,2,13,{1,2,1,0,0,0}];
checkCoverage[nCap,3,0,{0,0,0,0,0,0}];
guidedExample=rows[show["Coverage","M2019",nCap]][[2,4]];
check[activate[{guidedExample}]==={"Machine","M0180","test","guided",2,1} &&
  SelectFirst[testRuns,#["task"]==="M0180" && #["method"]==="guided" && #["replica"]===2&]["first"]===54,
  "M0180 walkthrough"];
Do[With[{out=activate[show[z,"M2019",nCap]]},
  check[First[out]==="Machine" && KeyExistsQ[entries,out[[2]]] && out[[3]]===entries[out[[2]]]["split"] &&
    out[[6]]===entries[out[[2]]]["size"] && out[[5]]>=1 && KeyExistsQ[methods,out[[4]]],{"open",z}]],
  {z,{"Comparison","Coverage","Training","Machine"}}];
trainingPanel=show["Training","M2019",nCap];
check[rows[trainingPanel][[All,5]]==={120,90,88},"overlap of reference formulas"];
link=FirstCase[trainingPanel,
  HoldPattern[Button[Style[Row[{"M1629",__}],___],action_,___]]:>HoldComplete[action],None,Infinity];
check[Block[{target="",split="",method="",replica=0,k=0,tab=""},
  ReleaseHold[link];{target,split,method,replica,k,tab}==={"M1629","train","guided",1,3,"Machine"}],
  "M1629 training link"];
example=SelectFirst[trainRuns,#["task"]==="M1629" && #["replica"]===1&];
check[example["first"]===66 && holds[example["winner"],{0,0,1,0}] &&
  !holds[entries["M1629"]["reference"],{0,0,1,0}],"M1629 weakening"];
go=FirstCase[show["Machine","M0001",nCap,0,controls],
  HoldPattern[InputField[Dynamic[_,f_],String,___]]:>f,$Failed,Infinity];
check[Block[{target="",split="train",k=1,replica=3,method="guided"},
  go["m2019"];go["unknown"];{target,split,k,replica}==={"M2019","test",3,1}],"machine ID input"];
Print["D2.5b notebook passed both input cells, ",Length[cases]," machines, ",
  Length[testRuns]," test runs, ",Length[trainRuns]," training runs, all tabs and navigation."];
End[];Exit[0];
