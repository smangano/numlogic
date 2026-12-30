(* Read-only D2.4 workbench. The archive and theorem verdicts are historical
   data. The arithmetic below is evaluated locally, without invoking a solver. *)
BeginPackage["OrbitEvolutionLab`D24Evolution`"];
D24EvolutionData::usage = "D24EvolutionData[] reads the bundled experiment and checks the schedule, links, recorded failed steps and witness words. Supply a local JSON path for another report.";
D24EvolutionView::usage = "D24EvolutionView[] opens the interactive invariant search workbench. D24EvolutionView[path] opens a local report. Hand controls are available only for the bundled plan.";
Begin["`Private`"];

snapshot=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","evolution.json"}]];
bundle=DirectoryName[snapshot];
methods=<|"enumerate"->"Enumeration","random"->"Random","evolve"->"Evolution","guided"->"Guided evolution"|>;
kinds=<|"direct"->"Base comparison","enumerate"->"Enumeration","fresh"->"Fresh draw",
  "mutate"->"Mutation","cross"->"Crossover","repair"->"Repair"|>;
results=<|"proved"->"Recorded proof","initial"->"Fails at start","step"->"Step fails","duplicate"->"Duplicate"|>;
stages=<|"initial"->"Initial values","grid"->"Test grid","solver"->"Solver","duplicate"->"Repeat"|>;
zero=<|"aux"->{0,0,0},"clauses"->{}|>;
initial[t_] := Append[t["start"],0];
next[t_,h_,{s_,l_,r_,v_},b_] := With[{row=t["rows"][[1+2 s+b]],a=h["aux"]},
  {row[[1]],row[[2]].{l,r,1},row[[3]].{l,r,1},a[[1]] v+a[[2+b]]}];
trace[t_,h_,w_] := FoldList[next[t,h,#1,#2]&,initial[t],w];
test[{q_,a_,b_,c_,m_,d_},{s_,l_,r_,v_}] := If[q=!=-1 && s=!=q,None,
  With[{z=a l+b r+c v},If[m===0,z>=d,Mod[z,m]===d]]];
goal[{_,l_,r_,_}] := l<=r;
holds[h_,x_] := goal[x] && AllTrue[h["clauses"],test[#,x]=!=False&];
wordQ[w_] := ListQ[w] && Length[w]<=16 && AllTrue[w,#===0 || #===1&];
taskQ[t_] := AssociationQ[t] && StringQ[t["name"]] && StringMatchQ[t["name"],RegularExpression["[ -~]{1,64}"]] &&
  MatchQ[t["start"],{0|1,_Integer,_Integer}] && Max[Abs[t["start"]]]<=64 && MatchQ[t["rows"],
    {Repeated[{0|1,{_Integer,_Integer,_Integer},{_Integer,_Integer,_Integer}},{4}]}] && Max[Abs[Flatten[t["rows"]]]]<=8;
clauseQ[z_] := MatchQ[z,{-1|0|1,_Integer,_Integer,_Integer,_Integer,_Integer}] &&
  0<Max[Abs[z[[2;;4]]]]<=4 && Abs[Last[z]]<=8 && (z[[5]]===0 || (2<=z[[5]]<=6 && 0<=z[[6]]<z[[5]]));
candidateQ[h_] := AssociationQ[h] && MatchQ[h["aux"],{_Integer,_Integer,_Integer}] &&
  Max[Abs[h["aux"]]]<=3 && ListQ[h["clauses"]] && Length[h["clauses"]]<=3 && AllTrue[h["clauses"],clauseQ];
stepQ[t_,h_,w_] := AssociationQ[w] && MatchQ[w["before"],{0|1,_Integer,_Integer,_Integer}] &&
  MatchQ[w["bit"],0|1] && w["after"]===next[t,h,w["before"],w["bit"]] &&
  holds[h,w["before"]] && !holds[h,w["after"]];
(* Rebuild the diversity archive from the prefix alone. Cells are indexed by
   added clause count, state guards, congruences and helper use, in that order. *)
cell[r_] := With[{cs=r["candidate"]["clauses"]},
  {Length[cs],AnyTrue[cs,First[#]=!=-1&],AnyTrue[cs,#[[5]]=!=0&],AnyTrue[cs,#[[4]]=!=0&]}];
cost[z_] := Total[Abs[Rest[z]]]+Boole[First[z]=!=-1]+2 Boole[z[[4]]=!=0];
rank[r_] := {-r["score"],Total[cost /@ r["candidate"]["clauses"]],r["i"]};
archive[a_] := Sort[Map[First[SortBy[#,rank]]["i"]&,GatherBy[a,cell]]];
rowQ[t_,r_] := With[{i=r["i"],h=r["candidate"],w=r["step"],s=r["status"]},
  KeyExistsQ[kinds,r["kind"]] && KeyExistsQ[stages,r["stage"]] && IntegerQ[r["score"]] && ListQ[r["parents"]] &&
  Length[r["parents"]]===Switch[r["kind"],"cross",2,"mutate"|"repair",1,_,0] &&
  DuplicateFreeQ[r["parents"]] && AllTrue[r["parents"],IntegerQ[#] && 1<=#<i&] && candidateQ[h] &&
  If[s==="step",stepQ[t,h,w],w===Null] && Switch[s,
    "initial",r["stage"]==="initial" && r["score"]===1 && !holds[h,initial[t]],
    "step",holds[h,initial[t]] && If[r["stage"]==="grid",2<=r["score"]<=1001,
      r["stage"]==="solver" && r["score"]===1002],
    "proved",r["stage"]==="solver" && r["score"]===1003 && holds[h,initial[t]],
    "duplicate",r["stage"]==="duplicate" && r["score"]===0,_,False]];
runQ[t_,r_,limit_] := With[{a=r["log"],first=r["first"]},
  MatchQ[a,{__Association}] && Length[a]<=limit && Lookup[a,"i"]===Range[Length[a]] &&
  First[a]["kind"]==="direct" && AssociationQ[First[a]["candidate"]] && KeySort[First[a]["candidate"]]===zero &&
  AllTrue[a,rowQ[t,#]&] && r["archive"]===archive[a] &&
  If[first===Null,Length[a]===limit && r["winner"]===Null && FreeQ[Lookup[a,"status"],"proved"],
    first===Length[a] && Position[Lookup[a,"status"],"proved"]==={{first}} &&
    r["winner"]===Last[a]["candidate"]]];
summaryQ[d_,active_] := Module[{a=d["runs"],s=d["summary"],wins,ids,check},
  wins=Select[a,IntegerQ[#["first"]]&];
  ids[m_] := Lookup[#,{"task","seed"}]& /@ Select[wins,#["method"]===m&];
  check[m_] := With[{x=s[m],rows=Select[a,#["method"]===m&],ok=Select[wins,#["method"]===m&]},
    AssociationQ[x] && x["runs"]===Length[rows] && x["wins"]===Length[ok] &&
      Sort[x["tasks"]]===Union[First /@ ids[m]] &&
      AssociationQ[x["origins"]] && KeySort[x["origins"]]===KeySort[Counts[Last[#["log"]]["kind"]& /@ ok]] &&
      x["proposals"]===Total[Length[#["log"]]& /@ rows] &&
      (m==="guided" || (Sort[x["guided_only"]]===Complement[ids["guided"],ids[m]] &&
        Sort[x["control_only"]]===Complement[ids[m],ids["guided"]]))];
  AssociationQ[s] && Sort[Keys[s]]===Sort[Keys[methods]] && AllTrue[Keys[methods],check] &&
    d["distinct"]["refutations"]===Length[d["controls"]]-Length[active] &&
    d["distinct"]["proofs"]===Length[DeleteDuplicates[{#["task"],KeySort[#["winner"]]}& /@ wins]]];
validQ[d_] := Module[{p=d["plan"],a=d["runs"],controls=d["controls"],tasks,order,active,slots},
  If[!AssociationQ[d] || d["format"]=!="oel.d24.evolution.v1" || !StringQ[d["plan_id"]] ||
    !StringMatchQ[d["plan_id"],RegularExpression["[0-9a-f]{64}"]] || !AssociationQ[p] ||
    p["format"]=!="oel.d24.plan.v1" || !MatchQ[p["tasks"],{__Association}] || !AllTrue[p["tasks"],taskQ] ||
    !MatchQ[p["seeds"],{__Integer}] || !DuplicateFreeQ[p["seeds"]] ||
    !AllTrue[p["seeds"],0<=#<2^32&] || p["methods"]=!=Keys[methods] ||
    !(IntegerQ[p["budget"]] && 1<=p["budget"]<=256) || Length[p["tasks"]]>16 || Length[p["seeds"]]>8 ||
    Length[p["tasks"]] Length[p["seeds"]] p["budget"]>8000 || !MatchQ[a,{___Association}] ||
    !MatchQ[controls,{__Association}],Return[False]];
  order=Lookup[p["tasks"],"name"];tasks=AssociationThread[order,p["tasks"]];
  If[!DuplicateFreeQ[order] || Lookup[controls,"task"]=!=order ||
    !AllTrue[controls,Function[c,c["word"]===Null ||
      (wordQ[c["word"]] && !goal[Last[trace[tasks[c["task"]],zero,c["word"]]]])]],Return[False]];
  active=Lookup[Select[controls,#["word"]===Null&],"task",{}];
  slots=Tuples[{active,p["seeds"],p["methods"]}];
  (Lookup[#,{"task","seed","method"}]& /@ a)===slots &&
    AllTrue[a,runQ[tasks[#["task"]],#,p["budget"]]&] && summaryQ[d,active]];
D24EvolutionData[path_String:snapshot] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>32*2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[validQ[d]],d,$Failed]]],$Failed]];
(* These examples are separate from the search log. A report for another
   plan must never inherit them just because a task name happens to match. *)
references[p_,order_] := Quiet[Check[Module[{controls,a},
  If[canonical[Import[FileNameJoin[{bundle,"evolution-plan.json"}],"RawJSON"]]=!=canonical[p],Return[<||>]];
  controls=Import[FileNameJoin[{bundle,"evolution-controls.json"}],"RawJSON"];
  a=Select[controls,KeyExistsQ[#,"candidate"]&];
  If[Sort[Lookup[a,"task"]]===Sort[order] && AllTrue[Lookup[a,"candidate"],candidateQ],
    AssociationThread[Lookup[a,"task"],Lookup[a,"candidate"]],<||>]],<||>]];
canonical[x_Association] := KeySort[canonical /@ x];
canonical[x_List] := canonical /@ x;
canonical[x_] := x;


navy=RGBColor["#19364B"]; teal=RGBColor["#006F6D"]; violet=RGBColor["#58529A"];
rust=RGBColor["#A34318"]; muted=RGBColor["#506675"]; sky=RGBColor["#EAF1F6"];
mint=RGBColor["#DAF0EA"]; apricot=RGBColor["#FCEBD9"]; lilac=RGBColor["#E8E6FA"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily->"Menlo",12,navy];
line[s_] := Pane[s,ImageSize->735];
note[s_,color_:sky] := Framed[line[s],FrameStyle->None,Background->color,FrameMargins->9];
table[header_,rows_,align_:Left] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ header],
  Alignment->{align,Center},Spacings->{1.45,.55},Background->{None,{sky,{White,GrayLevel[.97]}}}];
jump[id_,go_] := Button[Style["#"<>ToString[id],Bold,teal],go[id],Appearance->"Frameless"];
links[{},_] := hint["None"];
links[ids_,go_] := Grid[Partition[jump[#,go]& /@ ids,UpTo[10]],Spacings->{.6,.4}];
status[flag_] := If[TrueQ[flag],Style["Yes",Bold,teal],Style["No",Bold,rust]];
compact[n_] := If[IntegerLength[n] <= 9,n,Tooltip[ScientificForm[N[n],3],n]];
signed[n_] := If[n<0,"−",""]<>ToString[Abs[n]];
(* Keep labels inert. Render coefficients without generating executable input. *)
linear[weights_,symbols_] := Module[{terms},
  terms=MapThread[Function[{n,x},If[n===0,Nothing,{n,x}]],{weights,symbols}];
  If[terms==={},"0",StringJoin[MapIndexed[Function[{term,i},
    With[{n=First[term],x=Last[term]},
      If[i==={1},If[n<0,"−",""],If[n<0," − "," + "]]<>
      If[Abs[n]===1 && x=!="","",ToString[Abs[n]]]<>x]],terms]]]];
digits[{}]="ε";
digits[w_List] := StringJoin[ToString /@ w];


formula[{q_,a_,b_,c_,m_,d_}] := If[q===-1,"","s = "<>ToString[q]<>"   ⇒   "]<>
  linear[{a,b,c},{"L","R","H"}]<>If[m===0," ≥ "<>signed[d]," ≡ "<>ToString[d]<>"   (mod "<>ToString[m]<>")"];
helper[h_,b_] := linear[h["aux"][[{1,2+b}]],{"H",""}];
clauses[h_] := Prepend[formula /@ h["clauses"],"L ≤ R"];
truth[h_,x_] := Prepend[test[#,x]& /@ h["clauses"],goal[x]];
flag[None]=hint["Inactive"];flag[b_] := status[b];
attempt[r_,n_] := If[IntegerQ[r["first"]] && r["first"]<=n,r["first"],None];
count[a_,n_] := Count[a,r_/;IntegerQ[attempt[r,n]]];
firstProof[a_,n_] := SelectFirst[a,IntegerQ[attempt[#,n]]&,First[a]];
fraction[x_,y_] := Row[{x," / ",y}];
bar[x_,y_,color_] := Graphics[{{sky,Rectangle[{0,0},{1,1}]},{color,Rectangle[{0,0},{x/y,1}]}},
  PlotRange->{{0,1},{0,1}},ImageSize->{95,11},AspectRatio->Full,PlotRangePadding->0];
pick[r_,n_,open_] := With[{hit=attempt[r,n],t=r["task"],s=r["seed"],m=r["method"]},
  Button[Style[If[hit===None,"—",hit],If[hit===None,muted,teal],Bold],open[t,s,m],
    Background->If[hit===None,sky,mint],ImageSize->{53,25}]];

overview[totals_,order_,t_,seeds_,n_,open_,focus_] := Module[
  {all=GroupBy[totals,#["method"]&],chosen,cohort,ns=Length[seeds],wins,actions},
  cohort=Select[totals,#["task"]===t&];chosen=GroupBy[cohort,#["method"]&];
  wins[m_] := count[all[m],n];
  actions[m_] := With[{group=AssociationThread[Lookup[chosen[m],"seed"],chosen[m]]},
    Prepend[pick[group[#],n,open]& /@ seeds,methods[m]]];
  Column[{
    title["How many runs have reached a proof?"],
    table[{"Method","All runs","Share","Selected target","Try one run"},
      Map[Function[m,With[{w=wins[m],a=Length[all[m]],k=count[chosen[m],n],r=firstProof[chosen[m],n]},
        {methods[m],fraction[w,a],bar[w,a,If[m==="guided",violet,teal]],fraction[k,ns],
         Button[If[k>0,"Inspect proof","Inspect search"],open[t,r["seed"],m]]}]],Keys[methods]]],
    line[hint["Each target and seed contributes one trial. The same deterministic enumeration repeats for each seed. See Refutations for excluded targets."]],
    title[Row[{t,"     •     Proposal of first proof, by seed"}]],
    Pane[table[Prepend[seeds,"Method"],actions /@ Keys[methods],Center],
      ImageSize->{745,UpTo[200]},Scrollbars->Automatic],
    line[hint["Choose a cell for the candidate and its parents. A dash means the run has no recorded proof at this budget."]],
    title["Runs with proofs at this budget"],
    Pane[table[Prepend[Values[methods],"Target"],Map[Function[name,
      Prepend[Table[With[{w=count[Select[all[m],#["task"]===name&],n]},
        Style[fraction[w,ns],Which[w===0,muted,w===ns,teal,True,navy]]],{m,Keys[methods]}],
        Button[Style[name,If[name===t,teal,navy],Bold],focus[name],Appearance->"Frameless"]]],order],Center],
      ImageSize->{745,UpTo[180]},Scrollbars->Automatic]
  },Spacings->.8]];

badge[r_] := With[{s=r["status"]},
  Style[results[s],Bold,Switch[s,"proved",teal,"duplicate",muted,_,rust]]];
lineage[r_,n_,i_,go_,inspect_] := Module[
  {rows=Take[r["log"],UpTo[n]],item=r["log"][[i]],children,parents,h,comparisons},
  h=item["candidate"];
  parents=rows[[item["parents"]]];
  children=Lookup[Select[rows,MemberQ[#["parents"],i]&],"i",{}];
  comparisons=Map[Function[p,{jump[p["i"],go],kinds[p["kind"]],badge[p],
    Length[Intersection[p["candidate"]["clauses"],h["clauses"]]],p["candidate"]["aux"]===h["aux"]}],
    parents];
  Column[{
    Row[{title[Row[{"#",i,"     ",kinds[item["kind"]]}]],badge[item],hint[stages[item["stage"]]],
         hint[Row[{"Score   ",item["score"]}]]},Spacer[20]],
    table[{"Hypothesis","At the start"},
      MapThread[{mono[#1],flag[#2]}&,{clauses[h],truth[h,initial[inspect]]}]],
    line[Row[{"Start   (s, L, R) = ",inspect["start"],"    H = 0       H′ on 0   ",mono[helper[h,0]],
      "       H′ on 1   ",mono[helper[h,1]]}]],
    note[Switch[item["status"],
      "initial","This proposal already fails at the given start. Check the failed clause above.",
      "step","A transition breaks this proposal. Open Step test to examine that transition and try another bit.",
      "proved","The report records a verified proof. Each additional condition must persist along with L ≤ R.",
      _,"The search has seen this proposal before. Repetition still costs one attempt."]],
    title["Inheritance"],
    If[parents==={},hint["No parent was cited for this proposal."],
      table[{"Parent","Origin","Recorded result","Same clauses","Same helper"},comparisons]],
    line[hint["Same clauses counts identical additional conditions. A shared condition alone cannot establish that a parent was necessary."]],
    Row[{hint["Children in this prefix"],links[children,go]},Spacer[14]],
    title["Archive at this budget"],
    links[archive[rows],go]
  },Spacings->.85]];
archiveView[r_,n_,go_] := Module[{rows=Take[r["log"],UpTo[n]],ids,display},
  ids=archive[rows];
  display[x_] := With[{z=rows[[x]],children=Count[rows,y_/;MemberQ[y["parents"],x]]},
    Join[{jump[x,go],kinds[z["kind"]],z["score"],First[cell[z]]},
      (If[#,"Yes","—"]& /@ Rest[cell[z]]),{children}]];
  Column[{
    title[Row[{Length[ids]," archive cells after ",Length[rows]," proposals"}]],
    line["Each cell keeps one candidate for a combination of features. Higher score wins, then lower clause cost, then earlier arrival. Unused candidates may still occupy a cell."],
    Pane[table[{"ID","Origin","Score","Clauses","Guard","Mod","H","Children"},display /@ ids,Center],
      ImageSize->{745,UpTo[420]},Scrollbars->Automatic],
    line[hint["Choose a proposal to follow its ancestry. Children counts direct uses as a parent by this budget. Guard means a state condition. Mod means a congruence. H marks use of the helper register."]],
    note["An archive slot preserves a candidate for inspection. Only a recorded proof earns a success in the comparison."]
  },Spacings->.95]];


transitionTable[t_,h_] := table[{"State","Bit","Next state","L′","R′","H′"},
  MapIndexed[Function[{r,k},With[{b=Mod[First[k]-1,2]},
    {Quotient[First[k]-1,2],b,First[r],mono[linear[r[[2]],{"L","R",""}]],
      mono[linear[r[[3]],{"L","R",""}]],mono[helper[h,b]]}]],t["rows"]]];
stepTable[t_,h_,x_,bit_] := With[{y=next[t,h,x,bit]},
  Column[{
    table[{"","State","L","R","H","Invariant"},{
      Join[{"Before"},compact /@ x,{status[holds[h,x]]}],
      Join[{"After"},compact /@ y,{status[holds[h,y]]}]}],
    table[{"Condition","Before","After"},
      MapThread[{mono[#1],flag[#2],flag[#3]}&,{clauses[h],truth[h,x],truth[h,y]}]],
    note[Which[!holds[h,x],"This candidate excludes the state before the bit. Its induction step has no obligation here.",
      !holds[h,y],"The candidate holds before this bit and fails afterwards. This breaks the induction step.",
      True,"The candidate survives this particular transition. A proof must cover every transition allowed by the candidate."],
      If[holds[h,x] && holds[h,y],mint,apricot]]
  },Spacings->.7]];
(* Test this candidate on a parent's failed transition. Its own helper update
   always applies, even when the parent used different coefficients. *)
stepSources[t_,r_,parents_] := Join[
  If[AssociationQ[r["step"]],<|"Failed step"->r["step"]|>,<||>],
  Association[Map[("Parent #"<>ToString[#["i"]])->#["step"]&,Select[parents,AssociationQ[#["step"]]&]]],
  <|"Machine start"-><|"before"->initial[t],"bit"->0|>|>];
stepView[t_,r_,parents_] := With[{h=r["candidate"],cases=stepSources[t,r,parents]},
  Column[{
    title[Row[{"#",r["i"],"     •     What happens on the next bit?"}]],
    transitionTable[t,h],
    DynamicModule[{src=First[Keys[cases]],digit=First[cases]["bit"]},
      Column[{
        Row[{hint["State from"],SetterBar[Dynamic[src,Function[x,src=x;digit=cases[x]["bit"]]],Keys[cases]]},Spacer[12]],
        Row[{hint["Next bit"],SetterBar[Dynamic[digit],{0,1}],
          Dynamic[If[src==="Machine start","",Button["Recorded bit "<>ToString[cases[src]["bit"]],
            digit=cases[src]["bit"]]],TrackedSymbols:>{src}]},Spacer[12]],
        Dynamic[stepTable[t,h,cases[src]["before"],digit],TrackedSymbols:>{src,digit}]
      },Spacings->.7]],
    line[hint["A failed step can start from an unreachable state. Selecting a parent tries its failed step using this proposal's conditions and helper update."]]
  },Spacings->.85]];

traceTable[t_,h_,w_,control_] := With[{xs=trace[t,h,w]},
  Column[{
    note[Which[!goal[Last[xs]],"This word refutes the goal. The final registers satisfy L > R.",
       AnyTrue[xs,!goal[#]&],"A shorter prefix refutes the goal. Find the first row with L > R.",
       AnyTrue[xs,!holds[h,#]&],"The goal holds along this word but an added condition fails on a reachable state.",
       True,"The goal and every enabled condition hold on these prefixes. Finite testing alone cannot establish a proof."],
       If[AllTrue[xs,holds[h,#]&],mint,apricot]],
    Pane[table[If[control,{"Step","Bit","State","L","R","L ≤ R"},{"Step","Bit","State","L","R","H","L ≤ R","All conditions"}],
      MapIndexed[Function[{x,k},With[{i=First[k]-1},
        Join[{i,If[i===0,"Start",w[[i]]]},compact /@ If[control,Most[x],x],
          {status[goal[x]]},If[control,{},{status[holds[h,x]]}]]]],xs]],
      ImageSize->{745,UpTo[265]},Scrollbars->Automatic]
  },Spacings->.9]];
wordView[t_,h_,s_String] := If[StringLength[s]>32 || !StringMatchQ[s,RegularExpression["[01]*"]],
  Style["Enter up to 32 literal bits. Leave the field blank for the empty word.",rust],
  traceTable[t,h,ToCharacterCode[s]-48,False]];
wordView[___] := Style["Enter a string of bits.",rust];
trial[t_,r_] := With[{h=r["candidate"]},
  Column[{title[Row[{"#",r["i"],"     •     Follow a real input from the given start"}]],
    transitionTable[t,h],
    DynamicModule[{word="0101"},
      Column[{Row[{hint["Input bits"],InputField[Dynamic[word],String,FieldSize->26,ContinuousAction->True],
       Button["Empty ε",word=""],Button["0",word="0"],Button["1",word="1"],Button["0101",word="0101"]},Spacer[9]],
       Dynamic[wordView[t,h,word],TrackedSymbols:>{word}]}]],
    line[hint["Bits are read from left to right. Leading and trailing zeros count. Changing this word never changes a recorded result."]]
  },Spacings->.9]];
controlView[_,{}] := Column[{title["No refuting words in these controls"]}];
controlView[tasks_,controls_] := With[{names=Lookup[controls,"task"],w=AssociationThread[Lookup[controls,"task"],Lookup[controls,"word"]]},
  DynamicModule[{target=First[names]},Column[{
    title["Which targets fail on an actual input?"],
    line["A recorded word enters a state with L > R. These negative controls were kept separate from the search totals."],
    Row[{hint["Control"],PopupMenu[Dynamic[target],names]},Spacer[10]],
    Dynamic[With[{x=w[target]},Column[{
      Row[{"Recorded word    ",mono[digits[x]],Spacer[28],Length[x]," bits"}],
      traceTable[tasks[target],zero,x,True]
    },Spacings->1]],TrackedSymbols:>{target}]
  },Spacings->1]]];


(* Counterfactual comparison: fix task and seed and vary only the policy. *)
paired[totals_,t_,n_,open_] := Module[{by,cells,sets,all,pairRow,classify,firstKind,origins},
  by=GroupBy[totals,#["method"]&];all=Length[by["guided"]];
  sets=Map[Function[rows,Lookup[#,{"task","seed"}]& /@
    Select[rows,IntegerQ[attempt[#,n]]&]],by];
  classify[m_] := {Complement[sets["guided"],sets[m]],Intersection[sets["guided"],sets[m]],
    Complement[sets[m],sets["guided"]],all-Length[Union[sets["guided"],sets[m]]]};
  pairRow[m_] := With[{v=classify[m]},Prepend[Append[Length /@ Most[v],Last[v]],methods[m]]];
  cells[m_,list_] := With[{local=Cases[list,{key_,s_}/;key===t:>s]},
    If[local==={},hint["None"],Row[Function[s,Button[Style[s,Bold,teal],open[t,s,m],
      Appearance->"Frameless"]] /@ local,Spacer[12]]]];
  firstKind[r_] := If[IntegerQ[attempt[r,n]],r["origin"],None];
  origins=Map[Function[rows,Counts[firstKind /@ rows]],by];
  Column[{
    title["Does repairing failed proposals change the outcome?"],
    line["Each comparison pairs guided evolution with another method on the same target and seed. A gain means only guided evolution has a proof by this budget."],
    table[{"Other method","Gains","Both prove","Losses","Neither"},
      pairRow /@ Most[Keys[methods]],Center],
    title[Row[{"Inspect differences on ",t}]],
    table[{"Other method","Seeds with gains","Seeds with losses"},
      Map[Function[m,With[{v=classify[m]},{methods[m],cells["guided",v[[1]]],cells[m,v[[3]]]}]],Most[Keys[methods]]]],
    line[hint["Select a seed number to see the first successful proposal in the method that won that pair."]],
    title["Where did the first proof in each run come from?"],
    table[Prepend[Values[methods],"Origin"],
      KeyValueMap[Function[{k,v},Prepend[Lookup[#,k,0]& /@ Values[origins],v]],kinds],Center],
    line[hint["One first success per run. A mutation can depend on a fresh draw. Check Lineage for the parents."]]
  },Spacings->.8]];

reference[hand_,t_,r_,n_,open_] := Module[{h=Lookup[hand,t["name"],None],found=attempt[r,n],row},
  If[h===None,Return[Column[{title["No matching reference available"],
    line["The hand examples apply to the original plan only. Check the plan and the separate controls file."]}]]];
  row[z_] := Column[{Column[mono /@ clauses[z]],Row[{hint["H′ on 0    "],mono[helper[z,0]]}],
    Row[{hint["H′ on 1    "],mono[helper[z,1]]}]},Spacings->.65];
  Column[{
    title[Row[{t["name"],"     •     Supplied and generated hypotheses"}]],
    line["The reference was supplied by hand and withheld from the search. It illustrates one possible proof. Several different statements can prove the same goal."],
    table[{"Hand solution",Row[{methods[r["method"]],"    seed ",r["seed"]}]},
      {{Pane[row[h],330],Pane[If[found===None,hint["No proof by this budget."],
        Column[{row[r["winner"]],Button["Inspect proposal #"<>ToString[found],
          open[r["task"],r["seed"],r["method"]]]}]],330]}}],
    title["Machine and hand solution"],
    Row[{"Start   (s, L, R) = ",t["start"],"      H = 0"}],
    transitionTable[t,h],
    line[hint["The helper H follows the chosen word, but it cannot change either of the two machine registers. Every enabled condition is required."]]
  },Spacings->1]];

tabs={"Comparison","Pairs","Archive","Lineage","Step test","Word trace","Reference","Refutations"};
focusRow[r_,n_] := Min[n,Length[r["log"]]];
panel[$Failed,path_] := Column[{Style["Unable to read the evolution report.",Bold,rust],line[path],
  line["Choose a local JSON report with the expected plan, complete runs and valid evidence links."]}];
panel[d_,path_] := Module[{p=d["plan"],a=d["runs"],c=d["controls"],idx,order,start,
    tasks,totals,negative,hand},
  If[a==={},Return[controlView[AssociationThread[Lookup[p["tasks"],"name"],p["tasks"]],c]]];
  (* Keep the proposal logs in one kernel symbol per view. Copying them
     into a DynamicModule variable would serialize the full run on save. *)
  idx=GroupBy[a,{#["task"]&,#["seed"]&,#["method"]&},First];
  order=Select[Lookup[p["tasks"],"name"],KeyExistsQ[idx,#]&];
  tasks=AssociationThread[Lookup[p["tasks"],"name"],p["tasks"]];
  totals=Join[KeyTake[#,{"method","seed","task","first"}],<|"origin"->Last[#["log"]]["kind"]|>]& /@ a;
  negative=Select[c,ListQ[#["word"]]&];hand=references[p,order];
  start=SelectFirst[a,#["method"]==="guided" && IntegerQ[#["first"]] && #["first"]>1&,First[a]];
  With[{cohort=order,choices=p["seeds"],max=p["budget"],initialRun=start},
    DynamicModule[{names=cohort,seedsIn=choices,cap=max,
      target=initialRun["task"],seed=initialRun["seed"],method=initialRun["method"],budget=max,
      selected=Length[initialRun["log"]],tab="Comparison"},
      Column[{
        SetterBar[Dynamic[tab],tabs],
        Dynamic[If[tab==="Refutations" || !AssociationQ[idx],"",Column[{
          Row[{hint["Target"],PopupMenu[Dynamic[target,Function[t,
            target=t;selected=focusRow[idx[target][seed][method],budget]]],names],
            Spacer[8],hint["Budget"],Button["First",budget=1;selected=1],
            Slider[Dynamic[budget,Function[n,budget=n;selected=focusRow[idx[target][seed][method],n]]],
              {1,cap,1},ImageSize->184],
            Button["Full budget",budget=cap;selected=focusRow[idx[target][seed][method],cap]],
            Dynamic[title[Row[{budget," / ",cap}]]]},Spacer[8]],
          If[MemberQ[{"Comparison","Pairs"},tab],"",Row[{hint["Seed"],PopupMenu[Dynamic[seed,Function[s,
              seed=s;selected=focusRow[idx[target][s][method],budget]]],seedsIn],
            hint["Method"],PopupMenu[Dynamic[method,Function[m,
              method=m;selected=focusRow[idx[target][seed][m],budget]]],Normal[methods]]},Spacer[10]]]
        },Spacings->.5]],TrackedSymbols:>{tab}],
        Dynamic[Module[{r,open,focus,go,last,i,step,entry},
          If[!AssociationQ[idx],Return["Choose Evaluation → Evaluate Notebook to reload the saved experiment."]];
          r=idx[target][seed][method];
          open=(target=#1;seed=#2;method=#3;selected=focusRow[idx[#1][#2][#3],budget];tab="Lineage")&;
          focus=(target=#;selected=focusRow[idx[#][seed][method],budget])&;
          go=(selected=#)&;
          last=Min[budget,Length[r["log"]]];i=Min[selected,last];entry=r["log"][[i]];
          step=SelectFirst[Take[r["log"],last],#["status"]==="step"&,None];
          Which[tab==="Comparison",overview[totals,names,target,seedsIn,budget,open,focus],
            tab==="Pairs",paired[totals,target,budget,open],
            tab==="Archive",archiveView[r,budget,(selected=#;tab="Lineage")&],
            tab==="Reference",reference[hand,tasks[target],r,budget,open],
            tab==="Refutations",controlView[tasks,negative],
            True,Column[{
              With[{k=i,end=last,s=step},Row[{hint["Proposal"],Button["−",selected=Max[1,k-1]],
                PopupMenu[Dynamic[k,go],Range[end]],Button["+",selected=Min[k+1,end]],
                hint[Row[{"of ",end}]],Button["Last",selected=end],
                If[s===None,Nothing,Button["First failed step",selected=s["i"];tab="Step test"]]},Spacer[8]]],
              Switch[tab,"Lineage",lineage[r,budget,i,go,tasks[target]],
                "Step test",stepView[tasks[target],entry,r["log"][[entry["parents"]]]],
                "Word trace",trial[tasks[target],entry]]
            },Spacings->.8]]
        ],TrackedSymbols:>{tab,target,seed,method,budget,selected}],
        Tooltip[hint["Offline report     •     Recorded verdicts only. Use the driver for Lean replay."],path]
      },Spacings->1.1]
    ]]];
D24EvolutionView[path_String:snapshot] := panel[D24EvolutionData[path],path];
End[];
EndPackage[];
