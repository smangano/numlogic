(* D2.5b. Offline comparison of fixed training and held-out machine sets. *)
BeginPackage["OrbitEvolutionLab`D25Generated`"];
D25GeneratedData::usage="D25GeneratedData[] checks the local population and search records. Supply the paths of both JSON files to inspect a matching pair.";
D25GeneratedView::usage="D25GeneratedView[] opens the interactive comparison. The optional arguments are the population and search paths.";
Begin["`Private`"];

here=DirectoryName[ExpandFileName[$InputFileName]];
bundle=ExpandFileName[FileNameJoin[{here,"..","examples","d2"}]];
populationFile=FileNameJoin[{bundle,"generated.json"}];
reportFile=FileNameJoin[{bundle,"generated-learning.json"}];
Get[FileNameJoin[{here,"D24Evolution.wl"}]];
taskQ=OrbitEvolutionLab`D24Evolution`Private`taskQ;
candidateQ=OrbitEvolutionLab`D24Evolution`Private`candidateQ;
next=OrbitEvolutionLab`D24Evolution`Private`next;
trace=OrbitEvolutionLab`D24Evolution`Private`trace;
holds=OrbitEvolutionLab`D24Evolution`Private`holds;
initial=OrbitEvolutionLab`D24Evolution`Private`initial;
goal=OrbitEvolutionLab`D24Evolution`Private`goal;
zero=OrbitEvolutionLab`D24Evolution`Private`zero;
clauses=OrbitEvolutionLab`D24Evolution`Private`clauses;
helper=OrbitEvolutionLab`D24Evolution`Private`helper;
transitionTable=OrbitEvolutionLab`D24Evolution`Private`transitionTable;
wordView=OrbitEvolutionLab`D24Evolution`Private`wordView;
digits=OrbitEvolutionLab`D24Evolution`Private`digits;
table=OrbitEvolutionLab`D24Evolution`Private`table;
line=OrbitEvolutionLab`D24Evolution`Private`line;
note=OrbitEvolutionLab`D24Evolution`Private`note;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
title=OrbitEvolutionLab`D24Evolution`Private`title;
fraction=OrbitEvolutionLab`D24Evolution`Private`fraction;
bar=OrbitEvolutionLab`D24Evolution`Private`bar;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
muted=OrbitEvolutionLab`D24Evolution`Private`muted;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;

methods=<|"random"->"Random","guided"->"Guided","cheap"->"Low cost",
  "winners"->"Winners","retained"->"Retained","shuffled"->"Shuffled"|>;
learned={"winners","retained","shuffled"};
tabs={"Comparison","Coverage","Pairs","Training","Machine","Minimum","Word trace"};
raw[p_] := If[FileType[p]===File && FileByteCount[p]<=32*2^20,Import[p,"RawJSON"],$Failed];
signed[n_] := Style[If[n>0,"+"<>ToString[n],ToString[n]],Which[n>0,teal,n<0,rust,True,muted]];
box[text_,color_:sky] := note[Style[text,navy,12],color];

(* Reconstruct forced examples for one machine and helper update. A negative
   state must be excluded by induction, even if it is unreachable. *)
helpers=Select[Tuples[{{0,1},{-1,0,1},{-1,0,1}}],Rest[#]=!={0,0}&];
vectors=Select[Tuples[Range[-2,2],3],Total[Abs[#]]<=3 && MemberQ[Abs[#],1]&];
samples=Join@@Table[Tuples[{0,1},k],{k,0,4}];
shortWords=Rest[Take[samples,7]];
grid=Select[Tuples[{{0,1},Range[-4,6],Range[-4,6]}],#[[2]]<=#[[3]]&];
badStates[t_] := Map[Function[q,Module[{x=Append[q,0],w},
   w=SelectFirst[shortWords,Function[bits,!goal[Fold[next[t,zero,#1,#2]&,x,bits]]],None];
   If[w===None,Nothing,Append[q,w]]]],grid];
cubes[bad_] := Flatten[Table[Append[Most[x],h],{x,bad},{h,-1,1}],1];
num[n_] := DigitCount[n,2,1];
(* Encode, in a single integer, the negatives admitted by an atom that
   accepts all positives. Equal masks are interchangeable for this test. *)
masks[yes_,no_] := Module[{scores,points,m,ans,all=2^Length[no]-1},
  ans=Reap[
    Do[points=If[g===-1,yes,Select[yes,First[#]===g&]];
       scores=If[g===-1,ConstantArray[1,Length[no]],1-Unitize[no[[All,1]]-g]];
       Do[With[{pos=If[points==={},{},points[[All,2;;4]].v],neg=no[[All,2;;4]].v},
         With[{d=Min[3,Min[pos]]},If[d>=-2,
           Sow[{all-FromDigits[scores UnitStep[(d-1)-neg],2],Join[{g},v,{0,d}]}]]];
         Do[With[{rs=Union[Mod[pos,m]]},
           If[Length[rs]<=1,Do[
             Sow[{all-FromDigits[scores Unitize[Mod[neg-d,m]],2],Join[{g},v,{m,d}]}],
             {d,If[rs==={},Range[0,m-1],rs]}]]],{m,{2,3}}]],
         {v,vectors}],{g,{-1,0,1}}]][[2]];
  DeleteDuplicatesBy[Append[If[ans==={},{},First[ans]],{all,None}],First]];
(* Intersect at most two acceptance masks. Minimize the number of negatives
   still admitted by the smaller candidate. A nonempty remainder refutes it. *)
separator[t_,k_,aux_,bad_] := Module[{h=<|"aux"->aux|>,yes,no=cubes[bad],a,mask,cs,j,ix},
  yes=Last[trace[t,h,#]]& /@ samples;
  If[no==={},Return[$Failed]];
  a=If[k===1,{{2^Length[no]-1,None}},SortBy[masks[yes,no],num[First[#]]&]];
  mask=a[[1,1]];cs={a[[1,2]]};
  If[k===3,
    Do[With[{z=BitAnd[a[[j,1]],a[[j;;,1]]]},
      ix=First[Ordering[DigitCount[z,2,1],1]];
      If[num[z[[ix]]]<num[mask],mask=z[[ix]];cs={a[[j,2]],a[[j+ix-1,2]]}]],
      {j,Length[a]}]];
  ix=If[mask===0,1,Length[no]-IntegerExponent[mask,2]];
  <|"missed"->num[mask],"trial"-><|"clauses"->DeleteCases[cs,None],"aux"->aux|>,
    "point"->no[[ix]],"word"->Last[bad[[Ceiling[ix/3]]]]|>];

canonical=OrbitEvolutionLab`D24Evolution`Private`canonical;
digest[x_] := Hash[ExportString[canonical[x],"RawJSON","Compact"->True],"SHA256","HexString"];
hex[s_] := StringQ[s] && StringMatchQ[s,RegularExpression["[0-9a-f]{64}"]];
machineID[x_] := x["task"]["name"];
sizeQ[n_] := MemberQ[{1,2,3},n];
grammatical[h_] := candidateQ[h] && 1<=Length[h["clauses"]]<=3 &&
  h["clauses"]===Union[h["clauses"]] &&
  AllTrue[h["clauses"],Function[c,MemberQ[vectors,c[[2;;4]]] &&
    If[c[[5]]===0,-2<=Last[c]<=3,MemberQ[{2,3},c[[5]]]]]] &&
  If[AllTrue[h["clauses"],#[[4]]===0&],h["aux"]==={0,0,0},MemberQ[helpers,h["aux"]]];
caseQ[c_] := With[{t=c["task"],k=c["size"],h=c["reference"],a=c["lower"],f=c["failure"]},
  taskQ[t] && StringMatchQ[t["name"],RegularExpression["M[0-9]+"]] && hex[c["family"]] &&
  c["split"]===If[Mod[FromDigits[c["family"],16],6]===0,"test","train"] && sizeQ[k] &&
  grammatical[h] && Length[h["clauses"]]===k && holds[h,initial[t]] &&
  AssociationQ[a] && a["lower"]===k && a["positives"]===31 && a["helpers"]===16 &&
  IntegerQ[a["bad"]] && 1<=a["bad"]<=132 && IntegerQ[a["closest"]] && 1<=a["closest"]<=3 a["bad"] &&
  MatchQ[f,{0|1,_Integer,_Integer,{(0|1)..}}] && -4<=f[[2]]<=f[[3]]<=6 && Length[Last[f]]<=2 &&
  With[{p=Append[Most[f],0]},!holds[h,p] && !goal[Fold[next[t,zero,#1,#2]&,p,Last[f]]]]];
winQ[r_,n_] := IntegerQ[r["first"]] && r["first"]<=n;
runQ[r_,c_,n_] := With[{h=r["winner"],f=r["first"]},
  hex[r["digest"]] && IntegerQ[r["seed"]] && r["seed"]>=0 && IntegerQ[r["replica"]] &&
   If[f===Null,h===Null,IntegerQ[f] && 1<=f<=n && grammatical[h] &&
     Length[h["clauses"]]>=c["size"] && holds[h,initial[c["task"]]]]];
scheduleQ[a_,idx_,split_,ms_,p_,replicas_] := Module[{names,slots,wanted},
  If[!MatchQ[a,{__Association}],Return[False]];
  names=Keys[Select[idx,#["split"]===split&]];
  slots=Lookup[#,{"task","replica","method"}]& /@ a;
  wanted=Tuples[{names,Range[replicas],ms}];
  Sort[slots]===Sort[wanted] && AllTrue[a,runQ[#,idx[#["task"]],p["budget"]]&] &&
    AllTrue[GatherBy[a,Lookup[#,{"task","replica"}]&],SameQ@@Lookup[#,"seed"]&]];
summaryQ[a_,s_,n_] := Module[{by,won,stats,gs,early},
  by=GroupBy[a,#["method"]&];
  won=Map[Function[rs,Lookup[#,{"task","replica"}]& /@ Select[rs,IntegerQ[#["first"]]&]],by];
  gs=won["guided"];
  early[m_] := Sort[Lookup[#,{"task","replica","first"}]& /@ Select[by[m],winQ[#,11]&]];
  stats[m_] := With[{x=s[m],w=won[m]},AssociationQ[x] && x["runs"]===Length[by[m]] &&
    x["wins"]===Length[w] && x["tasks"]===Length[Union[First /@ w]] &&
    x["early"]===count[by[m],11] && x["proposals"]===Total[Replace[Lookup[by[m],"first"],Null->n,{1}]] &&
    x["guided_only"]===Length[Complement[gs,w]] && x["method_only"]===Length[Complement[w,gs]]];
  AssociationQ[s] && Sort[Keys[s]]===Sort[Keys[methods]] && AllTrue[Keys[methods],stats] &&
    SameQ@@(early /@ DeleteCases[Keys[methods],"random"])];
contrast[all_,pos_,n_,k_] := If[0<k<n,With[{v=1000 (pos/k-(all-pos)/(n-k))},
  Sign[v] Floor[Abs[v]+1/2]],ConstantArray[0,12]];
modelQ[m_,labels_] := AssociationQ[m] &&
  labels==={"One clause","Three clauses","State guard","Modulus 2","Modulus 3","Helper H",
    "L and R together","Opposite signs","Magnitude 2","Negative bound","Zero bound","Positive bound"} &&
  AllTrue[Lookup[m,{"examples","winners","retained"}],IntegerQ[#] && #>=0&] &&
  m["examples"]>=m["winners"]+m["retained"] && AssociationQ[m["weights"]] &&
  Sort[Keys[m["weights"]]]===Sort[learned] &&
  AllTrue[Values[m["weights"]],MatchQ[#,{Repeated[_Integer,{12}]}] && Max[Abs[#]]<=1000&] &&
  With[{tot=m["totals"],n=m["examples"]},AssociationQ[tot] &&
    Sort[Keys[tot]]===Sort[Prepend[learned,"all"]] &&
    AllTrue[Values[tot],MatchQ[#,{Repeated[_Integer,{12}]}] && 0<=Min[#]<=Max[#]<=n&] &&
    AllTrue[learned,Function[key,With[{k=m["winners"]+If[key==="winners",0,m["retained"]]},
      Max[tot[key]]<=k && Min[tot["all"]-tot[key]]>=0 && Max[tot["all"]-tot[key]]<=n-k &&
      m["weights"][key]===contrast[tot["all"],tot[key],n,k]]]]];
validation[c_,r_] := Module[{a=c["cases"],p=c["plan"],idx,names},
  If[!AssociationQ[c] || !AssociationQ[r] || c["format"]=!="oel.d25b.corpus.v1" ||
    r["format"]=!="oel.d25b.learning.v1" || !AssociationQ[p] || p["format"]=!="oel.d25b.plan.v1" ||
    !IntegerQ[p["budget"]] || !(1<=p["budget"]<=80) || p["methods"]=!=Keys[methods] ||
    !MemberQ[{1,2,3},p["training_replicas"]] || !MemberQ[{1,2},p["test_replicas"]] ||
    !MatchQ[a,{__Association}] || !DuplicateFreeQ[machineID /@ a] ||
    !AllTrue[a,caseQ] || !modelQ[r["model"],r["features"]],Return[False]];
  names=machineID /@ a;idx=AssociationThread[names,a];
  r["corpus_id"]===digest[c] && DuplicateFreeQ[Lookup[Lookup[a,"task"],"rows"]] &&
    r["training_id"]===digest[KeyTake[r,{"training","model","credits","deletions"}]] &&
    AllTrue[{"test","train"},Function[s,Union[Lookup[Select[a,#["split"]===s&],"size",{}]]==={1,2,3}]] &&
    scheduleQ[r["training"],idx,"train",{"guided"},p,p["training_replicas"]] &&
    scheduleQ[r["runs"],idx,"test",Keys[methods],p,p["test_replicas"]] &&
    summaryQ[r["runs"],r["summary"],p["budget"]] && AssociationQ[r["strata"]] &&
    AllTrue[{1,2,3},Function[k,summaryQ[Select[r["runs"],idx[#["task"]]["size"]===k&],
      r["strata"][ToString[k]],p["budget"]]]]];
D25GeneratedData[corpus_String:populationFile,report_String:reportFile] := Quiet[Check[
  With[{c=raw[corpus],r=raw[report]},If[TrueQ[validation[c,r]],<|"population"->c,"report"->r|>,$Failed]],$Failed]];

(* Only the held-out results depend on this prefix. All training data stay fixed. *)
count[rows_,n_] := Count[Lookup[rows,"first",{}],i_Integer/;i<=n];
sizeTitle[k_] := ToString[k]<>If[k===1," clause"," clauses"];
dim[m_] := Style[methods[m],Bold,If[m==="guided",violet,If[m==="cheap",rust,navy]]];
jump[text_,action_] := Button[Style[text,Bold,teal],action[],Appearance->"Frameless"];
overview[groups_,n_,open_] := Module[{rows,cap=Length[groups["guided"]]},
  rows[m_] := With[{a=groups[m]},With[{hits=Select[a,winQ[#,n]&],sub=GroupBy[a,#["size"]&]},
    Join[{dim[m],fraction[Length[hits],cap],bar[Length[hits],cap,If[m==="guided",violet,teal]]},
      Table[fraction[count[sub[k],n],Length[sub[k]]],{k,3}],
      {Length[Union[Lookup[hits,"task",{}]]],
        With[{q=If[hits==={},First[a],First[hits]]},jump["View",open[q]&]]}]]];
  Column[{
    title["Proofs on held-out machines"],
    line["Each machine is tested with several random seeds. The minimum counts extra clauses needed for induction in the fixed D2.4 search language."],
    table[{"Policy","Runs proved","Share","Min 1","Min 2","Min 3","Machines",""},rows /@ Keys[methods],Center],
    line[hint["Min 1, 2 and 3 count successful runs among machines with that minimum. Machines counts distinct targets solved at least once. View opens a successful run if available."]],
    title["When could parent selection matter?"],
    table[{"Minimum","Before voting","Voting reached","Guided wins later","Low cost wins later","Retained wins later"},
      Table[With[{a=Select[groups["cheap"],#["size"]===k&]},
        With[{early=count[a,Min[11,n]]},
          Join[{sizeTitle[k],early,If[n<12,0,Length[a]-early]},
            Table[count[Select[groups[m],#["size"]===k&],n]-early,
              {m,{"guided","cheap","retained"}}]]]],{k,3}],Center],
    box["The five evolutionary methods share their first 11 proposals. Only runs reaching #12 can make a parent choice. Low cost prefers cheaper formulas as parents. The minimum never enters a vote."]
  },Spacings->.95]];

(* A machine contributes at most once. Precompute whole curves from the
   first proof in either replica, then plot only the visible prefix. *)
palette=AssociationThread[Keys[methods],{muted,violet,rust,RGBColor["#3174BC"],teal,RGBColor["#A04482"]}];
curves[groups_,cap_] := Association@Table[k->Map[Function[rs,
  With[{rows=If[k===0,rs,Select[rs,#["size"]===k&]]},
    With[{first=GroupBy[Select[rows,IntegerQ[#["first"]]&],#["task"]&,Min[Lookup[#,"first"]]&]},
      Prepend[Accumulate[Lookup[Counts[Values[first]],Range[cap],0]],0]]]],groups],{k,0,3}];
coverage[graph_,groups_,n_,cap_,level_,open_] := Module[{colors=palette,rows,path,ymax,curve,display,total,
    solved,tally,link},
  rows=If[level===0,groups,Map[Select[#,Function[r,r["size"]===level]]&,groups]];
  total=Length[Union[Lookup[rows["guided"],"task"]]];
  (* Keep a successful replica for each machine before counting policies. *)
  solved=Map[Function[rs,DeleteDuplicatesBy[Select[rs,winQ[#,n]&],#["task"]&]],rows];
  tally=Counts[Lookup[Flatten[Values[solved]],"task",{}]];
  ymax=Max[2,Ceiling[1.15 Max[#[[n+1]]& /@ Values[graph]]]];
  path[m_] := With[{xs=Take[graph[m],n+1]},
    {colors[m],AbsoluteThickness[If[m==="guided" || m==="cheap",2.6,1.85]],
     Line[Transpose[{Range[0,n],xs}]],PointSize[.015],Point[{n,Last[xs]}]}];
  curve=Graphics[{{GrayLevel[.965],Rectangle[{n,0},{cap,ymax}]},
      {muted,Dashed,Line[{{n,0},{n,ymax}}]},path /@ Keys[methods]},
      Frame->True,FrameStyle->muted,FrameLabel->{"Proposals per run","Machines proved"},
      PlotRange->{{0,cap},{0,ymax}},PlotRangeClipping->False,GridLines->Automatic,
      GridLinesStyle->Directive[GrayLevel[.91],Thin],ImageSize->705,AspectRatio->.38];
  link[q_] := If[q===None,hint["—"],jump[q["task"],open[q]&]];
  display[m_] := With[{rs=solved[m],w=graph[m][[n+1]]},
    With[{exclusive=Select[rs,tally[#["task"]]===1&],names=Lookup[rs,"task",{}]},
      {Style[methods[m],colors[m],Bold],fraction[w,total],Length[exclusive],
       link[First[exclusive,None]],link[First[rs,None]],
       link[SelectFirst[rows[m],!MemberQ[names,#["task"]]&,None]]}]];
  Column[{
    title[Row[{"Distinct machines proved     •     ",Length[tally]," of ",total," across all policies"}]],curve,
    table[{"Policy","Machines proved","Exclusive","Example","First solved","First unresolved"},
      display /@ Keys[methods],Center],
    line[hint["Exclusive counts machines only this policy solved across both replicas. Click Example to inspect a winning replica. As the budget rises, other policies can catch up and the exclusive count can fall. Matching curves can overlap."]]
  },Spacings->.9]];

(* A pair always uses the same machine and the same seed. *)
pairs[groups_,idx_,level_,n_,open_] := Module[{ids,base,all,lookup,row,visible},
  visible=If[level===0,groups,Map[Select[#1,Function[r,r["size"]===level]]&,groups]];
  ids[rows_] := Lookup[#,{"task","replica"}]& /@ Select[rows,winQ[#,n]&];
  base=ids[visible["guided"]];all=Length[visible["guided"]];
  lookup[m_,list_] := If[list==={},hint["—"],With[{r=idx[First[list][[1]]][m][First[list][[2]]]},
    jump[Row[{r["task"],"  ·  ",r["replica"]}],open[r]&]]];
  row[m_] := With[{v=ids[visible[m]]},With[{gain=Complement[v,base],loss=Complement[base,v]},
    {dim[m],Length[gain],Length[Intersection[v,base]],Length[loss],all-Length[Union[v,base]],
       signed[Length[gain]-Length[loss]],lookup[m,gain],lookup["guided",loss]}]];
  Column[{
    title[Row[{"Matched comparisons with Guided     •     ",all," pairs per policy"}]],
    line["A gain means only the policy on that row found a proof. A loss means only Guided did. Click a machine and replica number at right to inspect the winning proof."],
    table[{"Policy","Gain","Both","Loss","Neither","Net","First gain","First loss"},
      row /@ DeleteCases[Keys[methods],"guided"],Center],
    box["Paired outcomes compare the same machine and seed at the selected budget. A new success on another seed can repeat a proof already found for that machine."],
    line[hint["A dash means there is no example in this group. Methods can make different choices and follow different histories after the same opening draws."]]
  },Spacings->1.2]];

training[info_,model_,labels_,focus_,large_,open_] := Module[{row},
  row[i_] := Prepend[Table[signed[model["weights"][m][[i]]],{m,learned}],labels[[i]]];
  Column[{
    title["Which machines trained the model?"],
    table[{"Minimum","Training","Proved in training","Test","Shared reference","Uses H"},
      Table[With[{s=info[k],j=k},{jump[sizeTitle[k],focus["train",j]&],s["train"],s["proved"],
        jump[s["test"],focus["test",j]&],s["shared"],s["helper"]}],{k,3}],Center],
    If[large==={},Nothing,Row[{hint["Three-clause training successes"],
      Row[Function[r,jump[Row[{r["task"],"    #",r["first"]}],open[r]&]] /@ Take[large,UpTo[4]],Spacer[16]]},Spacer[14]]],
    line[hint["Shared reference counts test machines whose supplied formula also appears in training. The learner never sees these references. Uses H counts references in both sets. A proof using H need not require it. Click a minimum or a test count to inspect a machine."]],
    title[Row[{model["examples"]," training examples     •     ",model["winners"]," winners     •     ",
          model["retained"]," credited failures"}]],
    table[Prepend[Values[KeyTake[methods,learned]],"Feature"],row /@ Range[Length[labels]]],
    line[hint["Weights compare how often a feature appears among credited and background examples, in parts per thousand. Each active feature contributes its weight to the parent vote."]],
    box["Winners credits proofs. Retained adds earlier failures sharing an essential clause. Shuffled distributes the extra credit at random within training machines. The budget slider changes only the test results."]
  },Spacings->.75]];

proof[h_] := Column[Join[mono /@ clauses[h],If[h["aux"]==={0,0,0},{},{
  lineHelper[0,h],lineHelper[1,h]}]],Spacings->.45];
lineHelper[b_,h_] := mono[Row[{"H′ on ",b,"    ",helper[h,b]}]];
atBudget[r_,n_] := If[winQ[r,n],r["winner"],None];
taskLabel[c_] := title[Row[{machineID[c],"    •    ",If[c["split"]==="train","Training","Test"],
   "    •    Minimum ",sizeTitle[c["size"]]}]];
slot[r_,n_,open_] := With[{x=r["first"],ok=winQ[r,n]},
  Button[Style[If[ok,x,"—"],Bold,If[ok,teal,muted]],open[r],Background->If[ok,mint,sky],ImageSize->{58,24}]];
machine[c_,idx_,r_,n_,open_] := Module[{t=c["task"],h=c["reference"],w=atBudget[r,n],replicas,policies},
  policies=Keys[idx];replicas=Keys[First[idx]];
  Column[{
    taskLabel[c],
    Row[{hint["Start    (s, L, R)"],mono[t["start"]],hint["H = 0"],
       hint["Replica"],r["replica"],hint["Seed"],mono[r["seed"]]},Spacer[10]],
    transitionTable[t,h],
    table[{"Reference",Row[{methods[r["method"]],"    •    ",If[w===None,"No proof yet",Row[{"Proof #",r["first"]}]]}]},
      {{Pane[proof[h],325],Pane[If[w===None,hint["No proof by this budget."],proof[w]],325]}}],
    line[hint["H′ in the table uses the reference update. All search methods see the same two-register machine. A proof can choose a different helper or omit H."]],
    title["First proof by replica"],
    table[Prepend[replicas,"Policy"],Table[Prepend[
      Table[slot[idx[m][i],n,open],{i,replicas}],dim[m]],{m,policies}],Center],
    line[hint["Choose a cell to compare its candidate with the reference. A dash means the search remains open at this budget. The Minimum and Word trace tabs follow this machine."]]
  },Spacings->.75]];

minimum[c_] := Module[{t=c["task"],k=c["size"],l=c["lower"],bad,tests,idx,distances,verified},
  bad=badStates[t];
  (* Compute the selected case only. With k=1 the empty conjunction
     ignores the helper. No saved mask or lower bound drives this check. *)
  tests=If[k===1,ConstantArray[separator[t,k,First[helpers],bad],Length[helpers]],
    separator[t,k,#,bad]& /@ helpers];
  If[MemberQ[tests,$Failed],Return[Column[{box["No forced negatives found on this machine.",apricot]}]]];
  distances=Lookup[tests,"missed"];idx=First[Ordering[distances,1]];
  verified=Length[bad]===l["bad"] && Min[distances]===l["closest"] && Min[distances]>0;
  Column[{
    taskLabel[c],
    line[Row[{"The reference proves the goal with ",sizeTitle[k],". Can ",
      Switch[k,1,"the goal alone",2,"one extra clause",3,"two extra clauses"]," suffice?"}]],
    box[If[verified,
        Row[{"Wolfram checked all ",Length[helpers]," helper updates. The best smaller candidate still admits ",
          Min[distances]," of ",3 Length[bad]," states that must be excluded."}],
        "The lower-bound calculation disagrees with the saved data."],If[verified,mint,apricot]],
    line[hint["Every candidate must include all 31 prefixes through four bits. It must exclude each sampled state that reaches L > R in one or two more bits. Each of those states is considered with H = −1, 0 and 1."]],
    title["A smaller candidate and one of its mistakes"],
    With[{results=tests,d=distances,p=idx},
      DynamicModule[{j=p},Column[{
        Row[{hint["Helper update  {p, z, o}"],PopupMenu[Dynamic[j],
          Table[v->Row[{helpers[[v]],"    •    ",d[[v]]," missed"}],{v,Length[helpers]}]],Button["Fewest missed",j=p]},Spacer[12]],
        Dynamic[With[{demo=results[[j]],h=results[[j]]["trial"]},
          With[{xs=FoldList[next[t,h,#1,#2]&,demo["point"],demo["word"]]},
            Column[{
              proof[h],
              Row[{hint["Start at the admitted state below and read"],mono[digits[demo["word"]]]},Spacer[8]],
              table[{"Step","Bit","State","L","R","H","L ≤ R","All clauses"},MapIndexed[
                Function[{x,pos},With[{i=First[pos]-1},Join[{i,If[i===0,"—",demo["word"][[i]]]},x,
                  {flag[goal[x]],flag[holds[h,x]]}]]],xs],Center]
            },Spacings->.75]]],TrackedSymbols:>{j}]
      },Spacings->.6]]],
    line[hint["H′ = p H + z on bit 0 and p H + o on bit 1. This state need not be reachable. Try Word trace for actual inputs. The minimum applies only to added clauses in the D2.4 generator grammar."]]
  },Spacings->.9]];
flag[q_] := If[TrueQ[q],Style["Yes",Bold,teal],Style["No",Bold,rust]];
wordTrace[c_,r_,n_] := With[{h=c["reference"],w=atBudget[r,n],t=c["task"]},
  Column[{
    taskLabel[c],
    DynamicModule[{word="0101",which=1},Column[{
      If[w===None,hint["The reference is available. This run has no proof at this budget."],
        SetterBar[Dynamic[which],{1->"Reference",2->"Search proof"}]],
      Row[{hint["Input bits"],InputField[Dynamic[word],String,FieldSize->24,ContinuousAction->True],
        Button["Empty ε",word=""],Button["0",word="0"],Button["1",word="1"],Button["0101",word="0101"]},Spacer[8]],
      Dynamic[With[{m=If[which===1,h,w]},Column[{proof[m],wordView[t,m,word]},Spacings->.8]],TrackedSymbols:>{word,which}]
    },Spacings->.8]],
    line[hint["Read bits from left to right. The first row is the given machine start. Every zero counts. A helper can change without changing the machine's state, L or R."]]
  },Spacings->.9]];

(* Keep all large tables in Module symbols on the kernel. The displayed
   DynamicModule stores only scalar selections. *)
panel[$Failed,paths_] := Column[{Style["Could not load the generated comparison.",Bold,rust],
  line["Keep both reports with the accompanying Wolfram packages. Use the D2.5b driver to check the files and replay the proofs."],Column[mono /@ paths]}];
panel[data_,paths_] := Module[{c=data["population"],r=data["report"],entries,indices,pools,byMethod,
    info,model,labels,graphs,trainingWins,largeWins,start,totals,trainingProofs},
  entries=AssociationThread[machineID /@ c["cases"],c["cases"]];
  model=r["model"];labels=r["features"];
  pools=GroupBy[c["cases"],{#["split"]&,#["size"]&},machineID /@ #&];
  trainingProofs=Counts[Lookup[Select[c["cases"],#["split"]==="train"&],"reference"]];
  trainingWins=Union[Lookup[Select[r["training"],IntegerQ[#["first"]]&],"task",{}]];
  largeWins=Select[r["training"],IntegerQ[#["first"]] && entries[#["task"]]["size"]===3&];
  info=Association@Table[k-><|"train"->Length[pools["train"][k]],"test"->Length[pools["test"][k]],
    "shared"->Count[pools["test"][k],id_/;KeyExistsQ[trainingProofs,entries[id]["reference"]]],
    "helper"->Count[c["cases"],x_/;x["size"]===k && x["reference"]["aux"]=!={0,0,0}],
    "proved"->Length[Intersection[pools["train"][k],trainingWins]]|>,{k,3}];
  indices=GroupBy[Join[r["runs"],r["training"]],{#["task"]&,#["method"]&,#["replica"]&},First];
  totals=Append[KeyTake[#,{"task","method","first","replica"}],"size"->entries[#["task"]]["size"]]& /@ r["runs"];
  byMethod=GroupBy[totals,#["method"]&];
  graphs=curves[byMethod,c["plan"]["budget"]];
  start=First[pools["test"][1]];
  With[{n=c["plan"]["budget"],s=start,a=c["plan"]["training_replicas"],b=c["plan"]["test_replicas"]},
    DynamicModule[{cap=n,tab="Comparison",split="test",level=0,k=1,target=s,method="cheap",replica=1,budget=n},
      Column[{
        SetterBar[Dynamic[tab],tabs],
        Dynamic[If[!AssociationQ[indices],"",Column[{
          If[MemberQ[{"Machine","Minimum","Word trace"},tab],
            With[{pool=pools[split][k]},
              With[{j=First@FirstPosition[pool,target]},
                Row[{SetterBar[Dynamic[split,Function[z,split=z;target=First[pools[z][k]];
                     If[z==="train",method="guided"];replica=1]],{"test"->"Test","train"->"Train"}],
                  hint["Minimum"],SetterBar[Dynamic[k,Function[z,k=z;target=First[pools[split][z]]]],{1,2,3}],
                  hint["Machine"],Button["−",target=pool[[Max[1,j-1]]]],
                  Tooltip[InputField[Dynamic[target,Function[z,With[{id=ToUpperCase[StringTrim[z]]},
                      If[KeyExistsQ[entries,id],target=id;split=entries[id]["split"];k=entries[id]["size"];
                        If[split==="train",method="guided"];replica=1]]]],String,FieldSize->7,ContinuousAction->False],
                    "Enter a machine ID from either group and press Return."],
                  Button["+",target=pool[[Min[Length[pool],j+1]]]],hint[Row[{j," / ",Length[pool]}]],
                  Slider[Dynamic[j,Function[z,target=pool[[z]]]],{1,Length[pool],1},ImageSize->115,
                     ContinuousAction->False]},Spacer[8]]]],Nothing],
          If[MemberQ[{"Machine","Word trace"},tab],Row[{
            If[split==="test",Row[{hint["Policy"],PopupMenu[Dynamic[method],Normal[methods]]},Spacer[8]],hint["Guided     •     Training at full budget"]],
            hint["Replica"],SetterBar[Dynamic[replica],Range[If[split==="test",b,a]]]},Spacer[10]],Nothing],
          If[MemberQ[{"Pairs","Coverage"},tab],Row[{hint["Minimum"],SetterBar[Dynamic[level],{0->"All",1->"1 clause",2->"2 clauses",3->"3 clauses"}]},Spacer[8]],Nothing],
          If[MemberQ[{"Comparison","Coverage","Pairs"},tab] || (split==="test" && MemberQ[{"Machine","Word trace"},tab]),
            Row[{hint["Test budget"],Button["First",budget=1],Slider[Dynamic[budget],{1,cap,1},ImageSize->225],
              Button["Full budget",budget=cap],Dynamic[title[Row[{budget," / ",cap}]]]},Spacer[9]],Nothing]
        },Spacings->.7]],TrackedSymbols:>{tab,split,k,target}],
        Dynamic[Module[{open,focus,item,run,limit},
          If[!AssociationQ[indices],Return["Choose Evaluation → Evaluate Notebook to reload the tables."]];
          open=(target=#["task"];split=entries[target]["split"];k=entries[target]["size"];
             method=#["method"];replica=#["replica"];tab="Machine")&;
          focus=(split=#1;k=#2;target=First[pools[split][k]];method="guided";replica=1;tab="Machine")&;
          item=entries[target];run=indices[target][method][replica];limit=If[split==="test",budget,cap];
          Switch[tab,
            "Comparison",overview[byMethod,budget,open],
            "Coverage",coverage[graphs[level],byMethod,budget,cap,level,open],
            "Pairs",pairs[byMethod,indices,level,budget,open],
            "Training",training[info,model,labels,focus,largeWins,open],
            "Machine",machine[item,indices[target],run,limit,open],
            "Minimum",minimum[item],
            "Word trace",wordTrace[item,run,limit]]
        ],TrackedSymbols:>{tab,level,target,method,replica,budget}],
        Tooltip[hint["Local reports     •     Recheck every proof with the Python and Lean driver."],Column[paths]]
      },Spacings->1.05]
    ]]];
D25GeneratedView[corpus_String:populationFile,report_String:reportFile] :=
  panel[D25GeneratedData[corpus,report],{corpus,report}];
End[];
EndPackage[];
