(* D2.5. All inputs are local. The viewer reconstructs ordinary parent choices,
   feature votes and the single-clause deletion tests, never a proof search. *)
BeginPackage["OrbitEvolutionLab`D25Learning`"];
D25LearningData::usage = "D25LearningData[] reads the bundled history comparison. Supply a local report path to inspect another run against the same D2.4 history.";
D25LearningView::usage = "D25LearningView[] opens the interactive comparison. D25LearningView[path] opens a matching local report.";
Begin["`Private`"];

here=DirectoryName[ExpandFileName[$InputFileName]];
bundle=ExpandFileName[FileNameJoin[{here,"..","examples","d2"}]];
snapshot=FileNameJoin[{bundle,"learning.json"}];
(* Share D2.4's arithmetic, validation, typography and ancestry view. *)
Get[FileNameJoin[{here,"D24Evolution.wl"}]];
runQ=OrbitEvolutionLab`D24Evolution`Private`runQ;
stepQ=OrbitEvolutionLab`D24Evolution`Private`stepQ;
rank=OrbitEvolutionLab`D24Evolution`Private`rank;
cell=OrbitEvolutionLab`D24Evolution`Private`cell;
lineage=OrbitEvolutionLab`D24Evolution`Private`lineage;
stepView=OrbitEvolutionLab`D24Evolution`Private`stepView;
stepTable=OrbitEvolutionLab`D24Evolution`Private`stepTable;
clauses=OrbitEvolutionLab`D24Evolution`Private`clauses;
formula=OrbitEvolutionLab`D24Evolution`Private`formula;
count=OrbitEvolutionLab`D24Evolution`Private`count;
pick=OrbitEvolutionLab`D24Evolution`Private`pick;
jump=OrbitEvolutionLab`D24Evolution`Private`jump;
table=OrbitEvolutionLab`D24Evolution`Private`table;
title=OrbitEvolutionLab`D24Evolution`Private`title;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
note=OrbitEvolutionLab`D24Evolution`Private`note;
line=OrbitEvolutionLab`D24Evolution`Private`line;
fraction=OrbitEvolutionLab`D24Evolution`Private`fraction;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
muted=OrbitEvolutionLab`D24Evolution`Private`muted;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
methods=<|"random"->"Random","guided"->"Guided","cheap"->"Low cost",
  "winners"->"Winners","retained"->"Retained","shuffled"->"Shuffled"|>;
learned={"winners","retained","shuffled"};
short=<|"random"->"Fresh proposals only","guided"->"Original D2.4 score",
  "cheap"->"Lower clause cost","winners"->"Learn from proofs",
  "retained"->"Include credited failures","shuffled"->"Shuffle extra credit"|>;

features[h_] := With[{c=h["clauses"]},Boole /@ {
  Length[c]===1,Length[c]===3,AnyTrue[c,First[#]=!=-1&],
  AnyTrue[c,#[[5]]===2&],AnyTrue[c,#[[5]]===3&],AnyTrue[c,#[[4]]=!=0&],
  AnyTrue[c,#[[2]] #[[3]]=!=0&],AnyTrue[c,#[[2]] #[[3]]<0&],
  AnyTrue[c,Max[Abs[#[[2;;4]]]]===2&],
  AnyTrue[c,#[[5]]===0 && Last[#]<0&],AnyTrue[c,#[[5]]===0 && Last[#]===0&],
  AnyTrue[c,#[[5]]===0 && Last[#]>0&]}];
vote[m_,w_,row_] := Switch[m,"guided",row["score"],"cheap",-rank[row][[2]],_,features[row["candidate"]].w];
override[v_] := v[[4]]=!=v[[5]];
votesQ[r_,model_] := Module[{a=r["log"],m=r["method"],v=r["votes"],w,slots,ranks,values,archive=<||>,valid=True,j=0},
  If[!MatchQ[v,{{_Integer,_Integer,_Integer,_Integer,_Integer,_Integer,_Integer}...}],Return[False]];
  If[m==="random",Return[v==={} && AllTrue[Rest[a],#["kind"]==="fresh"&]]];
  slots=Select[Range[12,Length[a]],Mod[#,10]>=2&];
  If[(First /@ v)=!=slots || !AllTrue[Rest[a],Function[z,
    Which[z["i"]<=10 || Mod[z["i"],10]===0,z["kind"]==="fresh",
      Mod[z["i"],10]===1,z["parents"]==={z["i"]-1},True,Length[z["parents"]]>0]]],Return[False]];
  w=Lookup[model["weights"],m,{}];
  ranks=rank /@ a;values=vote[m,w,#]& /@ a;
  Do[With[{z=a[[i]]},
    If[i>=12 && Mod[i,10]>=2,
      With[{c=v[[++j]]},
        With[{x=c[[2]],y=c[[3]],base=c[[4]],chosen=c[[5]]},
          If[!MemberQ[Values[archive],x] || !MemberQ[Values[archive],y] || Min[x,y]<=1 ||
            base=!=If[OrderedQ[ranks[[{x,y}]]],x,y] ||
            c[[6;;7]]=!=values[[{x,y}]] || chosen=!=Which[c[[6]]>c[[7]],x,c[[6]]<c[[7]],y,True,base] ||
            First[z["parents"]]=!=chosen,valid=False;Break[]]]]];
    With[{key=cell[z]},If[!KeyExistsQ[archive,key] || OrderedQ[ranks[[{i,archive[key]}]]],AssociateTo[archive,key->i]]]],
    {i,Length[a]}];
  valid];
summaryQ[a_,s_] := Module[{wonIDs},
  wonIDs=Map[Function[rows,Lookup[#,{"task","seed"}]& /@ Select[rows,IntegerQ[#["first"]]&]],GroupBy[a,#["method"]&]];
  AssociationQ[s] && Sort[Keys[s]]===Sort[Keys[methods]] &&
  AllTrue[Keys[methods],Function[m,Module[{x=s[m],rows=Select[a,#["method"]===m&],ok,v},
    ok=Select[rows,IntegerQ[#["first"]]&];v=Join@@Lookup[rows,"votes"];
    AssociationQ[x] && x["runs"]===Length[rows] && x["direct"]===Count[Lookup[rows,"first"],1] &&
      x["wins"]===Length[ok] && Sort[x["tasks"]]===Union[Lookup[ok,"task",{}]] &&
      Sort[x["retained_only"]]===Complement[wonIDs["retained"],wonIDs[m]] &&
      Sort[x["comparison_only"]]===Complement[wonIDs[m],wonIDs["retained"]] &&
      x["proposals"]===Total[Length /@ Lookup[rows,"log"]] && x["votes"]===Length[v] &&
      x["overrides"]===Count[v,z_/;override[z]]]]]];

(* Turn a history reference into a checked worked example. The credit belongs
   to an ancestor carrying a clause whose deletion breaks this particular proof. *)
evidence[c_,idx_,tasks_,groups_] := Module[{t=c["task"],s=c["seed"],m=c["method"],j=c["ancestor"],
    f=c["first"],k=c["clause"],r,z,h,a,g,p,keep,subset,clause,ancestors},
  If[!StringQ[t] || !StringQ[m] || !AllTrue[{s,j,f,k},IntegerQ] || !(1<=j<f) || k<1,Return[$Failed]];
  r=idx[t][s][m];
  If[!AssociationQ[r] || r["first"]=!=f,Return[$Failed]];
  z=r["log"][[j]];h=r["winner"];a=z["candidate"];
  If[!MemberQ[{"initial","step"},z["status"]] || k>Length[h["clauses"]],Return[$Failed]];
  clause=h["clauses"][[k]];
  If[!MemberQ[a["clauses"],clause] || (clause[[4]]=!=0 && h["aux"]=!=a["aux"]),Return[$Failed]];
  ancestors=FixedPoint[Function[ids,Union[ids,Flatten[Lookup[r["log"][[ids]],"parents"]]]],{f}];
  If[!MemberQ[ancestors,j],Return[$Failed]];
  g=SelectFirst[groups,#["task"]===t && KeySort[#["candidate"]]===KeySort[h]&];
  If[!AssociationQ[g],Return[$Failed]];
  keep=Delete[Range[Length[h["clauses"]]],k];
  subset=SelectFirst[g["subsets"],#["keep"]===keep&];
  p=Append[h,"clauses"->h["clauses"][[keep]]];
  If[!AssociationQ[subset] || subset["status"]=!="step" || !stepQ[tasks[t],p,subset["step"]],Return[$Failed]];
  Join[c,<|"before"->z,"winner"->h,"clauseData"->clause,"reduced"->p,"failure"->subset["step"]|>]];

support[prior_,cases_] := Module[{rows,add},
  add=GroupBy[cases,#["task"]&];
  rows=GroupBy[prior["runs"],#["task"]&];
  KeyValueMap[Function[{name,runs},Module[{cs,ws,extra},
    cs=DeleteDuplicates[KeySort /@ Lookup[Select[Join@@Lookup[runs,"log"],
      #["status"]=!="duplicate" && #["candidate"]["clauses"]=!={}&],"candidate",{}]];
    ws=DeleteDuplicates[KeySort /@ Select[Lookup[runs,"winner"],AssociationQ[#] && #["clauses"]=!={}&]];
    extra=Complement[KeySort[#["before"]["candidate"]]& /@ Lookup[add,name,{}],ws];
    <|"task"->name,"examples"->Length[cs],"winners"->Length[ws],"retained"->Length[extra],
      "all"->Total[features /@ cs],"won"->Total[features /@ ws],"added"->Total[features /@ extra]|>]],rows]];
contrast[all_,positive_,n_,k_] := With[{x=1000 (positive/k-(all-positive)/(n-k))},Sign[x] Floor[Abs[x]+1/2]];
modelQ[s_,names_,m_] := Module[{selected,n,w,k,total,pos,ww=m["weights"]},
  selected=Select[s,!MemberQ[m["held"],#["task"]]&];
  {n,w,k,total,pos}=Total[Lookup[selected,#]]& /@ {"examples","winners","retained","all","won"};
  Sort[m["training"]]===Complement[names,m["held"]] && m["examples"]===n && m["winners"]===w &&
    m["retained"]===k && AssociationQ[ww] && Sort[Keys[ww]]===Sort[learned] &&
    AllTrue[Values[ww],MatchQ[#,{Repeated[_Integer,{12}]}] && Max[Abs[#]]<=1000&] &&
    ww["winners"]===contrast[total,pos,n,w] &&
    ww["retained"]===contrast[total,pos+Total[Lookup[selected,"added"]],n,w+k]];
raw[p_] := If[FileType[p]===File && FileByteCount[p]<=32*2^20,Import[p,"RawJSON"],$Failed];
previous[] := Module[{d=OrbitEvolutionLab`D24Evolution`D24EvolutionData[],a,p,names,tasks},
  p=raw[FileNameJoin[{bundle,"learning-plan.json"}]];
  a=raw[FileNameJoin[{bundle,"evolution-deletions.json"}]];
  If[!AssociationQ[d] || !AssociationQ[p] || !AssociationQ[a] || a["report_id"]=!=p["source"] ||
      p["methods"]=!=Keys[methods] || !MatchQ[p["groups"],{{__String}..}] ||
      !MatchQ[p["seeds"],{__Integer}] || !DuplicateFreeQ[p["seeds"]] ||
      !DisjointQ[p["seeds"],d["plan"]["seeds"]] || !IntegerQ[p["budget"]] || !(1<=p["budget"]<=256),
    Return[$Failed]];
  names=Flatten[p["groups"]];tasks=d["plan"]["tasks"];
  If[Sort[names]=!=Union[Lookup[d["runs"],"task"]],Return[$Failed]];
  <|"plan"->p,"tasks"->AssociationThread[Lookup[tasks,"name"],tasks],"prior"->d,"audit"->a["groups"],
    "index"->GroupBy[d["runs"],{#["task"]&,#["seed"]&,#["method"]&},First]|>];
validate[d_,source_] := Module[{p=d["plan"],a=d["runs"],models=d["models"],rows,by,cases,names},
  If[!AssociationQ[source] || !AssociationQ[d] || d["format"]=!="oel.d25.learning.v1" ||
    !AssociationQ[p] || KeySort[p]=!=KeySort[source["plan"]] ||
    d["features"]=!={"One clause","Three clauses","State guard","Modulus 2","Modulus 3","Helper H",
      "L and R together","Opposite signs","Magnitude 2","Negative bound","Zero bound","Positive bound"} ||
    !MatchQ[a,{__Association}] || !MatchQ[models,{__Association}] ||
    Lookup[models,"held"]=!=p["groups"] || !MatchQ[d["credits"],{___Association}] ||
    !DuplicateFreeQ[KeySort /@ d["credits"]],Return[$Failed]];
  names=Flatten[p["groups"]];
  If[(Lookup[#,{"task","seed","method"}]& /@ a)=!=Tuples[{names,p["seeds"],p["methods"]}] ||
    d["distinct"]["proofs"]=!=Length[DeleteDuplicates[{#["task"],KeySort[#["winner"]]}& /@
      Select[a,AssociationQ[#["winner"]]&]]],
    Return[$Failed]];
  cases=evidence[#,source["index"],source["tasks"],source["audit"]]& /@ d["credits"];
  If[!AllTrue[cases,AssociationQ],Return[$Failed]];
  rows=support[source["prior"],cases];
  by=Association[Flatten[Function[m,Map[#->m&,m["held"]]] /@ models]];
  If[!AllTrue[models,modelQ[rows,names,#]&] ||
    !AllTrue[a,runQ[source["tasks"][#["task"]],#,p["budget"]] && votesQ[#,by[#["task"]]]&] ||
    !summaryQ[a,d["summary"]],Return[$Failed]];
  <|"report"->d,"cases"->cases,"tasks"->source["tasks"],"models"->by|>];
load[path_] := Quiet[Check[With[{d=raw[path]},If[AssociationQ[d],validate[d,previous[]],$Failed]],$Failed]];
D25LearningData[path_String:snapshot] := With[{x=load[path]},If[AssociationQ[x],x["report"],$Failed]];


(* Compare only prefixes of the saved runs. The teaching examples on the
   last two tabs always come from the earlier D2.4 history. *)
noteBox[s_,color_:mint] := note[Style[s,navy,12],color];
tally[r_] := Join[KeyTake[r,{"task","method","seed","first"}],
  <|"slots"->(First /@ r["votes"]),"changes"->(First /@ Select[r["votes"],override])|>];
won[r_,n_] := IntegerQ[r["first"]] && r["first"]<=n;
through[list_,n_] := Count[list,i_/;i<=n];
overview[totals_,t_,seeds_,n_,open_] := Module[{by,selected,summary,actions},
  by=GroupBy[totals,#["method"]&];
  selected=GroupBy[Select[totals,#["task"]===t&],{#["method"]&,#["seed"]&},First];
  summary[m_] := With[{a=by[m],b=Values[selected[m]]},{
    Style[methods[m],If[m==="retained",teal,navy],Bold],fraction[count[a,n],Length[a]],
    Length[Union[Lookup[Select[a,won[#,n]&],"task",{}]]],fraction[count[b,n],Length[b]],
    If[m==="random" || n<12,hint["—"],fraction[Total[through[#["changes"],n]& /@ a],Total[through[#["slots"],n]& /@ a]]]}];
  actions[m_] := Prepend[pick[selected[m][#],n,open]& /@ seeds,methods[m]];
  Column[{
    title["Which searches found proofs?"],
    table[{"Policy","All runs","Tasks solved","This target","Changed choices"},summary /@ Keys[methods],Center],
    line[hint["Changed choices counts departures from the original score among the parent votes actually taken. The archive can change after each decision."]],
    title[Row[{t,"     •     First proof by seed"}]],
    table[Prepend[seeds,"Policy"],actions /@ Keys[methods],Center],
    line[hint["Click a number for its proof or a dash for an unfinished search at this budget."]],
    noteBox["Winners learns from successful hypotheses. Retained also credits failures that share a necessary clause. Shuffled assigns the extra credit at random within the same earlier tasks."],
    line[hint["Guided uses the D2.4 score. Low cost prefers simpler parents. Random draws fresh candidates without parent votes."]]
  },Spacings->.9]];

pairs[totals_,t_,n_,open_] := Module[{by,sets,all,base,others,counts,cells,detail},
  by=GroupBy[totals,#["method"]&];base="retained";others=DeleteCases[Keys[methods],base];
  sets=Map[Function[a,Lookup[#,{"task","seed"}]& /@ Select[a,won[#,n]&]],by];
  all=Length[by[base]];
  counts[m_] := {methods[m],Length[Complement[sets[base],sets[m]]],Length[Intersection[sets[base],sets[m]]],
    Length[Complement[sets[m],sets[base]]],all-Length[Union[sets[base],sets[m]]]};
  cells[x_,y_] := With[{ids=Cases[Complement[sets[x],sets[y]],{key_,v_}/;key===t:>v]},
    If[ids==={},hint["—"],Row[Function[s,Button[Style[s,Bold,teal],open[t,s,x],
      Appearance->"Frameless"]] /@ ids,Spacer[12]]]];
  detail[m_] := {methods[m],cells[base,m],cells[m,base]};
  Column[{
    title["When does crediting earlier failures change the outcome?"],
    line["Each pair uses the same target, seed and budget. A gain means only Retained found a proof. A loss means only the other policy succeeded."],
    table[{"Other policy","Gains","Both prove","Losses","Neither"},counts /@ others,Center],
    title[Row[{t,"     •     Seeds where the outcomes differ"}]],
    table[{"Other policy","Gains","Losses"},detail /@ others,Center],
    line[hint["Click a seed number for the successful proposal in that pair."]],
    noteBox["Compare Winners first. Shuffled tests whether the identity of the credited failures mattered. A gain on a new seed may repeat a proof found on another seed."]
  },Spacings->.9]];

signed[x_] := Style[If[x>0,"+"<>ToString[x],ToString[x]],Which[x>0,teal,x<0,rust,True,muted],12];
weights[model_,labels_] := Module[{m=model["weights"],w},
  w[i_] := Prepend[signed[m[#][[i]]]& /@ learned,labels[[i]]];
  Column[{
    title["What did the search learn from earlier tasks?"],
    Row[{hint["Excluded"],Style[StringRiffle[model["held"],", "],Bold,teal]},Spacer[12]],
    line[Row[{hint["Available"],Spacer[12],StringRiffle[model["training"],", "]}]],
    line[Row[{model["examples"]," distinct training examples     •     ",model["winners"]," winners     •     ",
      model["retained"]," extra credited failures"}]],
    table[{"Feature","Winners","Retained","Shuffled"},w /@ Range[Length[labels]]],
    line[hint["Each weight is 1,000 times the difference in feature frequencies between credited and background examples, rounded to an integer. Add the weights of the features present to rank a candidate."]],
    noteBox["The model cannot use the target's old runs. Phase and Two phases are always excluded together. The other tasks supply data only when they have nonempty proposals."]
  },Spacings->.8]];

selectedVotes[r_,n_] := Select[r["votes"],First[#]<=n&];
decision[r_,n_,slot_,model_,labels_,go_,move_] := Module[{a=r["log"],m=r["method"],v=selectedVotes[r,n],
    ids,j,x,y,base,chosen,vx,vy,w,rows,scoreRow,description,deltas,options,changed},
  If[v==={},Return[Column[{title["No parent vote at this budget"],line[Which[
    m==="random","Random search always draws a fresh candidate.",
    IntegerQ[r["first"]] && r["first"]<=n,"This run found a proof before the first tournament.",
    True,"First-parent votes start at proposal 12. Every tenth proposal is fresh and gets the next turn as a parent. Raise the budget to inspect a vote."]]}]]];
  ids=First /@ v;changed=Select[v,override];
  {j,x,y,base,chosen,vx,vy}=SelectFirst[v,First[#]===slot&,SelectFirst[v,override,First[v]]];
  options=Map[First[#]->(ToString[First[#]]<>If[override[#],"   •",""])&,v];
  scoreRow[i_,value_] := With[{q=a[[i]]},{jump[i,go],Column[mono /@ clauses[q["candidate"]]],q["score"],
    value,If[i===base,"Yes","—"],If[i===chosen,Style["Yes",Bold,teal],"—"]}];
  description=Which[x===y,"The two draws picked the same parent. Repeated draws are allowed.",
    vx===vy,"The vote tied. The original score, cost and arrival order decide.",
    base=!=chosen,"The policy changed the first parent. This can also change later candidates.",
    True,"The policy and the original ranking chose the same parent."];
  deltas=If[MemberQ[learned,m],
    w=model["weights"][m];rows=Transpose[{labels,features[a[[x]]["candidate"]],features[a[[y]]["candidate"]],w}];
    rows=Select[rows,#[[2]]+#[[3]]>0&];
    Pane[table[{"Active feature","Weight","For #"<>ToString[x],"For #"<>ToString[y]},
      {#[[1]],signed[#[[4]]],signed[#[[2]] #[[4]]],signed[#[[3]] #[[4]]]}& /@ rows],
      ImageSize->{745,UpTo[230]},Scrollbars->Automatic],
    line[hint[If[m==="guided","Guided votes with the original score.",
      "Low cost votes with the negative total cost of the added clauses."]]]];
  Column[{
    title[Row[{methods[m],"     •     Which parent was used for #",j,"?"}]],
    With[{current=j,k=FirstPosition[ids,j][[1]],p=ids,cs=changed},Row[{
      hint["Proposal"],Button["−",move[p[[Max[1,k-1]]]]],PopupMenu[Dynamic[current,move],options],
      Button["+",move[p[[Min[Length[p],k+1]]]]],
      If[cs==={},hint["No changes"],Button["First change",move[First[First[cs]]]]],
      hint[Row[{Length[cs]," of ",Length[p]," changed   •   marked by dots"}]]},Spacer[8]]],
    table[{"Parent","Hypothesis","Score","Vote","Default","Chosen"},{scoreRow[x,vx],scoreRow[y,vy]}],
    noteBox[description,If[base===chosen,mint,apricot]],
    deltas,
    Row[{hint["Child"],jump[j,go],hint["Click the child or either parent to inspect its lineage."]},Spacer[12]]
  },Spacings->.9]];

caseLabel[c_] := StringJoin[c["task"],"   •   ",c["method"],"   seed ",ToString[c["seed"]],
  "       #",ToString[c["ancestor"]]," → #",ToString[c["first"]],"    clause ",ToString[c["clause"]]];
earlier[cases_,tasks_,model_,current_,move_] := Module[{e=cases[[current]],w,included,before,options},
  w=e["failure"];included=MemberQ[model["training"],e["task"]];before=e["before"];
  options=Thread[Range[Length[cases]]->(caseLabel /@ cases)];
  Column[{
    title["Which earlier failures earned credit?"],
    PopupMenu[Dynamic[current,move],options],
    noteBox[If[included,"Included in this target's training history.",
      "Excluded from this target's training history. Choose a target outside this group to include it."],
      If[included,mint,apricot]],
    table[{"D2.4 attempt","Conditions"},{
      {Row[{"#",e["ancestor"],If[before["status"]==="step","   Step failed","   Start failed"]}],
        Column[mono /@ clauses[before["candidate"]]]},
      {Row[{"#",e["first"],"   Proof"}],Column[mono /@ clauses[e["winner"]]]}}],
    Row[{title["Remove"],mono[formula[e["clauseData"]]],hint["from the proof and try bit"],w["bit"]},Spacer[10]],
    stepTable[tasks[e["task"]],e["reduced"],w["before"],w["bit"]],
    line[hint["The same clause occurred in a failed ancestor. Removing it breaks this particular induction. This does not tell us whether a different search could have produced the same clause."]]
  },Spacings->.8]];

tabs={"Comparison","Pairs","Weights","Decisions","Lineage","Step test","Earlier failures"};
panel[$Failed,path_] := Column[{Style["Unable to read the D2.5 report.",Bold,rust],line[path],
  line["Keep the notebook and its Wolfram files in the repository. Check learning.json, the D2.5 plan, the saved D2.4 run and its clause deletions."]}];
panel[x_,path_] := Module[{d=x["report"],idx,totals,models,tasks,cases,labels,start},
  (* The full logs live in the kernel. Only control values are serialized. *)
  idx=GroupBy[d["runs"],{#["task"]&,#["seed"]&,#["method"]&},First];
  totals=tally /@ d["runs"];models=x["models"];tasks=x["tasks"];cases=x["cases"];labels=d["features"];
  start=SelectFirst[totals,#["method"]==="retained" && #["task"]==="Ratio" && #["seed"]===7&,First[totals]];
  With[{cohort=Flatten[d["plan"]["groups"]],choices=d["plan"]["seeds"],max=d["plan"]["budget"],
      t0=start["task"],s0=start["seed"],first=Length[idx[start["task"]][start["seed"]]["retained"]["log"]]},
    DynamicModule[{names=cohort,seedsIn=choices,cap=max,target=t0,seed=s0,method="retained",
        budget=max,selected=first,slot=0,ref=1,tab="Comparison"},
      Column[{
        SetterBar[Dynamic[tab],tabs],
        Dynamic[With[{reset=(selected=Min[budget,Length[idx[target][seed][method]["log"]]];slot=0)&},
          Column[{
            Row[{hint["Target"],PopupMenu[Dynamic[target,Function[t,target=t;reset[]]],names],
              If[MemberQ[{"Weights","Earlier failures"},tab],Nothing,
                Row[{hint["Budget"],Button["First",budget=1;reset[]],
                  Slider[Dynamic[budget,Function[n,budget=n;reset[]]],{1,cap,1},ImageSize->185],
                  Button["Full budget",budget=cap;reset[]],Dynamic[title[Row[{budget," / ",cap}]]]},Spacer[8]]]},
              Spacer[12]],
            If[MemberQ[{"Decisions","Lineage","Step test"},tab],
              Row[{hint["Policy"],PopupMenu[Dynamic[method,Function[m,method=m;reset[]]],Normal[methods]],
                hint["Seed"],PopupMenu[Dynamic[seed,Function[s,seed=s;reset[]]],seedsIn],
                Dynamic[hint[short[method]]]},Spacer[10]],Nothing]
          },Spacings->.6]],TrackedSymbols:>{tab}],
        Dynamic[Module[{r,open,go,last,i,entry},
          If[!AssociationQ[idx],Return["Choose Evaluation → Evaluate Notebook to reload the saved experiment."]];
          r=idx[target][seed][method];
          open=(target=#1;seed=#2;method=#3;slot=0;selected=Min[budget,Length[idx[#1][#2][#3]["log"]]];tab="Lineage")&;
          go=(selected=#;tab="Lineage")&;
          last=Min[budget,Length[r["log"]]];i=Min[selected,last];entry=r["log"][[i]];
          Switch[tab,
            "Comparison",overview[totals,target,seedsIn,budget,open],
            "Pairs",pairs[totals,target,budget,open],
            "Weights",weights[models[target],labels],
            "Earlier failures",earlier[cases,tasks,models[target],ref,(ref=#)&],
            "Decisions",decision[r,budget,slot,models[target],labels,go,(slot=#)&],
            _,Column[{
              With[{k=i,end=last},Row[{hint["Proposal"],Button["−",selected=Max[1,k-1]],
                PopupMenu[Dynamic[k,(selected=#)&],Range[end]],Button["+",selected=Min[k+1,end]],
                hint[Row[{"of ",end}]],Button["Last",selected=end],
                If[MemberQ[First /@ r["votes"],k],Button["This decision",slot=k;tab="Decisions"],Nothing]},
                Spacer[8]]],
              If[tab==="Lineage",lineage[r,budget,i,go,tasks[target]],
                stepView[tasks[target],entry,r["log"][[entry["parents"]]]]]
            },Spacings->.8]]
        ],TrackedSymbols:>{tab,target,seed,method,budget,selected,slot,ref}],
        Tooltip[hint["Offline report     •     Replay the recorded proofs with the Python and Lean driver."],path]
      },Spacings->1]
    ]]];
D25LearningView[path_String:snapshot] := panel[load[path],path];
End[];
EndPackage[];
