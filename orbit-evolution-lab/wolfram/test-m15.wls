(* Run with WolframKernel -noinit -script test-m15.wls, from any directory.
   Add --fixture-only while preparing the experiment, before the report exists. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
failed = 0;
test[ok_,text_] := If[TrueQ[ok],Print["PASS  ",text],failed++;Print["FAIL  ",text]];
book = Get[FileNameJoin[{here,"M15Procedures.nb"}]];
inputs = Cases[book,Cell[BoxData[boxes_],"Input",___] :> MakeExpression[boxes,StandardForm],Infinity];
test[Head[book]===Notebook && Length[inputs]===3 && FreeQ[book,_RunProcess|_StartProcess|_URLRead|_SystemOpen],
  "Local notebook and three input cells"];
panels = Check[ReleaseHold /@ (inputs /. HoldPattern[NotebookDirectory[]] :> here),$Failed];
test[Count[panels,_DynamicModule]===2 && And@@(Head[ToBoxes[#]]===DynamicModuleBox& /@ Rest[panels]),
  "Notebook-relative package load and both interactive panels"];

Begin["OrbitEvolutionLab`M15`Private`"];
fixtureProof = <|"id"->1,"at"->12,"kind"->"binding","program"->"ReleaseHold[never]","claim"->"Sample output",
  "verdict"->"checked","parents"->{},"evidence"->"Do not execute this text."|>;
fixture = <|"format"->"oel.m15.v3","methods"->methods,"budget"->4800,
  "audits"->{}, "runs" -> Flatten[Table[
    <|"method"->m, "seed"->s, "cpu"->120., "attempts"->30, "success"->False, "status"->"test",
      "probes"->IntegerString[s],"counts"-><|"failed"->25,"sample"->5|>,"calls"-><||>,"best"->1,"tables"->0,"distinct"->7,"certificate"->Null,
      "checked"->1, "records"->{fixtureProof,Join[fixtureProof,<|"id"->2,"at"->24,"parents"->{1},
        "verdict"->"rejected"|>]}|>,
    {m,methods},{s,seeds}]]|>;
(* Exercise the reader via an actual file, then replace it with invalid JSON. *)
tmp = CreateTemporary[];
Export[tmp,fixture,"RawJSON"];
report=ReadM15[tmp];
test[AssociationQ[report] && First[report["runs"]]["records"][[1]]["program"]==="ReleaseHold[never]",
  "JSON numbers, booleans and inert program text"];
Export[tmp,StringReplace[ExportString[fixture,"RawJSON"],"\"budget\""->"\"budget\": 1, \"budget\""],"Text"];
test[FailureQ[ReadM15[tmp]],"Duplicate JSON keys rejected"];
DeleteFile[tmp];
test[FailureQ[ReadM15[tmp]],"Missing report rejected"];
firstRun=First[fixture["runs"]];
broken[change_] := FailureQ[validate[ReplacePart[fixture,{Key["runs"],1} -> Join[firstRun, change]]]];
test[broken[<|"success"->True|>] && broken[<|"cpu"->121|>] && broken[<|"probes"->"different"|>] && broken[<|"seed"->1|>] &&
  broken[<|"records"->{Join[fixtureProof,<|"parents"->{5}|>],Last[firstRun["records"]]}|>] &&
  broken[<|"records"->{fixtureProof,fixtureProof}|>] &&
  broken[<|"records"->{Join[fixtureProof,<|"at"->31|>]}|>],
  "Inconsistent win, excess CPU, duplicate slot, future link, duplicate ID and out-of-range attempt rejected"];

views[d_] := Module[{slots,boxes,actions,clicks,linksRead,records},
  slots=GroupBy[d["runs"],#["method"]&,Function[group,Association[(#["seed"]->#)& /@ group]]];
  test[Head[ToBoxes[comparison[d]]]===DynamicModuleBox,"Comparison panel"];
  clicks = Table[
    boxes=ToBoxes[grid[slots,key,{First[methods],0},Function[{m,s},{m,s}]]];
    actions=Cases[boxes,ButtonBox[_,ButtonFunction:>a_,___] :> a,Infinity];
    actions===Tuples[{methods,seeds}], {key,{"proof","cpu","attempts","checked"}}];
  test[And@@clicks,"All 128 method, presentation and metric button actions"];
  test[AllTrue[d["runs"],Head[ToBoxes[runView[#]]]===DynamicModuleBox&],"All slot panels"];
  linksRead = AllTrue[d["runs"], Function[r,
    records = r["records"];
    AllTrue[Range[Length[records]],Function[j,
      boxes=ToBoxes[archive[records,j,False,Identity]];
      Cases[boxes,ButtonBox[_,ButtonFunction:>a_,___] :> a,Infinity]===records[[j]]["parents"] &&
      Cases[ToBoxes[archive[records,j,True,Identity]],ButtonBox[_,ButtonFunction:>a_,___] :> a,Infinity]===
        Join[records[[j]]["parents"], #["id"]& /@ Select[Drop[records,j],MemberQ[#["parents"],records[[j]]["id"]]&]]
      ]]]];
  test[linksRead,"Prior-only links and subsequent-use opt-in"]];
views[report];
test[!auditsQ[report["runs"],{firstRun}],"Spurious deletion run rejected"];
test[Length[priceEdges]===120 && DuplicateFreeQ[First /@ priceEdges] &&
   Sort[First /@ priceEdges]===Sort[DeleteDuplicates[Join[First /@ priceEdges,priceEdges[[All,2]]]]] &&
   MemberQ[priceEdges,{{_,_,0,_},{_,_,9,_},-1}] && MemberQ[priceEdges,{{_,_,9,_},{_,_,0,_},1}],
  "Every admissible row and signed residue crossings"];
test[!validPricesQ[ConstantArray[0,240]] && !validPricesQ[{}] &&
   Head[ToBoxes[priceView[ConstantArray[0,240]]]]===DynamicModuleBox,
  "Invalid price tables fail and audit controls render"];

a=events[159485]; b=events[73737];
test[a[[All,1]]==={0,0,0} && a[[All,3]]==={{0,4983},{2,155},{5,4}} &&
  (counter /@ a[[All,3]])==={3,2,2},"159485 at tick zero"];
test[b[[All,1]]==={0,12,17,22} && b[[All,3]]==={{3,2304},{0,86762},{2,23994},{4,6110}} &&
  (width /@ b[[All,3,2]])==={12,17,15,13},"73737 after three extensions"];
test[AllTrue[Join[a,b],Function[e, Nest[advance,If[First[e]==0 && e[[4,1]]==0,{0,4983},{3,2304}],First[e]]===e[[4]]]],
  "Fixed cut at matching ticks"];
test[advance[{1,0}]==={2,0} && advance[{2,0}]==={3,1} && mark[{0,2}]==3 && counter[{0,2}]==0,
  "Dropped cell, padded mark and canonical counter"];
test[FreeQ[Table[ToBoxes[referencePanel[x,i,c,k]],{x,{159485,73737}},{i,Length[events[x]]},{c,{3,4}},{k,{"G","B","O"}}],
   $Failed|_Missing|_Part], "All 42 generated reference views"];
If[!MemberQ[$CommandLine,"--fixture-only"],
  saved=ReadM15[];
  test[AssociationQ[saved],"Published snapshot"];
  If[AssociationQ[saved],
    views[saved];
    test[AllTrue[saved["audits"],Function[audit,
      With[{r=SelectFirst[saved["runs"],#["method"]==="evolution" && #["seed"]===audit["seed"]&]},
        Count[ToBoxes[slotView[r,audit]],_DynamicModuleBox,Infinity]>=2]]],"Paired deletion panels"];
    test[AllTrue[Select[saved["runs"],#["success"]&],Function[r,
      With[{prices=r["certificate"]["prices"]},
        AllTrue[priceEdges,slack[prices,#]>=0&] &&
        !validPricesQ[ReplacePart[prices,offset[First[SelectFirst[priceEdges,Last[#]==1&]]]->0]]]]],
      "Saved prices pass and a zero price before a rise fails"],
    Print[saved]]];
End[];
Exit[Boole[failed>0]];
