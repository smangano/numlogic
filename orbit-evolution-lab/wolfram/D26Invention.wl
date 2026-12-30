(* Read-only D2.6 workbench. Imported conditions are data, never code. *)
BeginPackage["OrbitEvolutionLab`D26Invention`"];
D26InventionData::usage="D26InventionData[] validates the saved comparison of new measurements and reconstructs the base exclusions.";
D26InventionView::usage="D26InventionView[] opens the interactive comparison of the frozen libraries and their proofs.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D25Generated.wl"}]];
bundle=OrbitEvolutionLab`D25Generated`Private`bundle;
raw=OrbitEvolutionLab`D25Generated`Private`raw;
digest=OrbitEvolutionLab`D25Generated`Private`digest;
helpers=OrbitEvolutionLab`D25Generated`Private`helpers;
vectors=OrbitEvolutionLab`D25Generated`Private`vectors;
box=OrbitEvolutionLab`D25Generated`Private`box;
proof=OrbitEvolutionLab`D25Generated`Private`proof;
jump=OrbitEvolutionLab`D25Generated`Private`jump;
initial=OrbitEvolutionLab`D24Evolution`Private`initial;
next=OrbitEvolutionLab`D24Evolution`Private`next;
trace=OrbitEvolutionLab`D24Evolution`Private`trace;
holds=OrbitEvolutionLab`D24Evolution`Private`holds;
goal=OrbitEvolutionLab`D24Evolution`Private`goal;
test=OrbitEvolutionLab`D24Evolution`Private`test;
formula=OrbitEvolutionLab`D24Evolution`Private`formula;
linear=OrbitEvolutionLab`D24Evolution`Private`linear;
helper=OrbitEvolutionLab`D24Evolution`Private`helper;
transitionTable=OrbitEvolutionLab`D24Evolution`Private`transitionTable;
wordView=OrbitEvolutionLab`D24Evolution`Private`wordView;
table=OrbitEvolutionLab`D24Evolution`Private`table;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
title=OrbitEvolutionLab`D24Evolution`Private`title;
fraction=OrbitEvolutionLab`D24Evolution`Private`fraction;
bar=OrbitEvolutionLab`D24Evolution`Private`bar;
flag=OrbitEvolutionLab`D24Evolution`Private`flag;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;

tabs={"Comparison","Library","Origins","Base failure","Proof","Word trace"};
noH={0,0,0};
actor[h_] := If[h["aux"]===noH,hint["No helper"],
  Row[{hint["H′ on 0"],mono[helper[h,0]],hint["H′ on 1"],mono[helper[h,1]]},Spacer[8]]];
wordTrace[t_,h_] := DynamicModule[{bits="0101"},Column[{
  title["Follow the registers from their actual start"],
  Row[{hint["Bits"],InputField[Dynamic[bits],String,FieldSize->24,ContinuousAction->True],
    Button["Empty ε",bits=""],Button["0",bits="0"],Button["1",bits="1"],Button["0101",bits="0101"]},Spacer[7]],
  proof[h],Dynamic[wordView[t,h,bits],TrackedSymbols:>{bits}],
  line[hint["The proofs in this comparison leave H at zero. The same input always gives the same L and R."]]
},Spacings->.85]];

trainFile=FileNameJoin[{bundle,"d26-train.json"}];
reportFile=FileNameJoin[{bundle,"d26-test.json"}];
samples=OrbitEvolutionLab`D25Generated`Private`samples;
digits=OrbitEvolutionLab`D24Evolution`Private`digits;
methods=<|"learned"->"Learned","random"->"Random","ordered"->"Size order",
   "tight_random"->"Random tight","tight_ordered"->"Size tight",
   "threshold"->"Wider bounds","preimage"->"Preimage"|>;
labels=Join[{"L","R"},Flatten[Table[u<>"′("<>ToString[s]<>","<>ToString[b]<>")",
   {s,0,1},{b,0,1},{u,{"L","R"}}]]];
recipeQ[r_] := MatchQ[r,{_Integer,_Integer,_Integer}] && 0<=r[[1]]<=9 &&
  0<=r[[2]]<=9 && Abs[r[[3]]]<=2;
recipeName[{i_,j_,k_}] := linear[{1,k},labels[[1+{i,j}]]];
(* Drop offsets before combining coefficient rows. Keep the sign. *)
coordinates[t_] := Join[IdentityMatrix[2],Flatten[t["rows"][[All,2;;3,1;;2]],1]];
recipeVector[t_,{i_,j_,k_}] := With[{r=coordinates[t]},
  With[{v=r[[i+1]]+k r[[j+1]]},If[v==={0,0},v,v/(GCD@@v)]]];
baseQ[a_] := MemberQ[vectors,a[[2;;4]]] &&
  If[a[[5]]===0,-2<=a[[6]]<=3,MemberQ[{2,3},a[[5]]]];
visiblePoints[t_] := Last[trace[t,<|"aux"->noH|>,#]][[2;;3]]& /@ samples;
generate[t_,r_,xs_] := With[{v=recipeVector[t,r]},With[{d=Min[8,Min[xs.v]]},
  With[{a=Join[{-1},v,{0,0,d}]},If[v==={0,0} || Max[Abs[v]]>4 || d< -8 || baseQ[a],None,a]]]];

(* Filtering the positive examples by the point's state checks the strongest
   applicable guard. A condition true globally is true in that state too.
   Test all thresholds via the strongest one and every residue via unanimity. *)
points[t_,h_] := Last[trace[t,h,#]]& /@ samples;
admittedQ[yes_,p_,vspec_:vectors] := Module[{q=Select[yes,First[#]===First[p]&],z,vs,mins},
  If[q==={},Return[False]];
  z=vspec.Rest[p];vs=q[[All,2;;4]].Transpose[vspec];
  mins=Min /@ Transpose[vs];
  And@@MapThread[(#1< -2 || #2>=Min[3,#1])&,{mins,z}] &&
    AllTrue[{2,3},Function[m,With[{w=Mod[vs,m]},
      Total[Unitize[Mod[First[w]-z,m]] (1-Unitize[Total[Abs[Transpose[Transpose[w]-First[w]]]]])]===0]]]];
obstructionQ[t_,b_] := AssociationQ[b] && MemberQ[helpers,b["aux"]] &&
  MatchQ[b["point"],{0|1,_Integer,_Integer,_Integer}] &&
  -4<=b["point"][[2]]<=b["point"][[3]]<=6 && Abs[Last[b["point"]]]<=1 &&
  MatchQ[b["word"],{(0|1)..}] && Length[b["word"]]<=2 &&
  !goal[Fold[next[t,b,#1,#2]&,b["point"],b["word"]]] && admittedQ[points[t,b],b["point"]];

reference="reference";
choices=Append[methods,reference->"Supplied"];
proved[c_,m_] := m===reference || c["results"][m]["status"]==="proved";
winner[c_,m_] := If[m===reference,c["reference"],c["results"][m]["winner"]];
added[c_,m_] := If[m===reference,{},c["results"][m]["added"]];
status[c_,m_] := Switch[c["results"][m]["status"],
  "proved",Style["Proved",Bold,teal],"excluded",Style["Excluded",Bold,rust],_,hint["Inconclusive"]];
visiblePoint[b_] := Append[Most[b["point"]],0];
outside[h_,p_] := Select[h["clauses"],test[#,p]===False&];

(* Compare the necessary conditions of any induction with the checked proof. *)
failure[c_,m_] := With[{t=c["task"],bs=c["base"],h=winner[c,m]},
  DynamicModule[{i=1},Column[{
      title["Why does every proof in the base language fail?"],
      line["Any proof must accept all 31 words of length zero to four. Every base condition that accepts their endpoints also admits the marked point. Starting there, just one or two bits make L exceed R."],
      Row[{hint["Helper"],PopupMenu[Dynamic[i],MapIndexed[First[#2]->Row[{First[#2],"    ",actor[#1]}]&,bs]]},Spacer[12]],
      Dynamic[With[{b=bs[[i]]},With[{p=b["point"],w=b["word"]},
        Column[{
          table[{"","Bit","State","L","R","H","L ≤ R"},
            MapIndexed[Function[{x,k},With[{j=First[k]-1},Join[
              If[j===0,{Style["Point",Bold,rust],"—"},{"Step "<>ToString[j],w[[j]]}],x,{flag[goal[x]]}]]],
              FoldList[next[t,b,#1,#2]&,p,w]]],
          box["This point is hypothetical. Reaching it from the start would contradict the supplied proof. The contradiction rules out a proof using any number of base conditions with this helper.",apricot],
          title["Does the chosen proof distinguish this point?"],
          If[h===Null,hint["Choose a method with a proof or select Supplied."],Column[{
              table[{"Condition rejecting the point","At the start","At the point"},
                {mono[formula[#]],flag[test[#,initial[t]]],flag[test[#,visiblePoint[b]]]}& /@ outside[h,visiblePoint[b]]],
              line[hint["The proof needs to exclude the point before the first bit is read. These conditions go beyond the base vocabulary."]]
            },Spacings->.75]],
          line[hint["All 16 helper choices have a witness. Conditions that ignore H are covered by any one of these tests."]]
        },Spacings->.8]]],TrackedSymbols:>{i}]
    },Spacings->.9]]];

transfer[c_,m_] := Select[Keys[methods],Function[k,proved[c,k] &&
  AllTrue[winner[c,k]["clauses"],baseQ[#] || MemberQ[Lookup[added[c,m],"atom"],#]&]]];
miss[c_,m_] := With[{r=c["results"][m],other=transfer[c,m]},
  Which[r["status"]==="excluded",box["No conjunction from the visible base and these four additions suffices without H. Choose Supplied to inspect a proof using other conditions.",apricot],
    r["closed"],Column[{
      box["Z3 accepted a closed set including the goal. The search did not finish with a short proof within the budget.",apricot],
      If[other==={},Nothing,line[Row[{"Choose ",Style[Row[Lookup[methods,other]," or "],Bold]," to see a checked proof. Every condition it uses was also available here. The recorded search receives no extra credit."}]]]
    },Spacings->.55],
    True,box["The budget ran out before the closure check finished. Choose Supplied to inspect a proof.",apricot]]];
proofView[c_,m_] := With[{t=c["task"],h=winner[c,m],new=added[c,m]},
  Column[{
    title["How does the selected proof work?"],
    Row[{hint["Start    (s, L, R)"],mono[t["start"]],hint["H = 0"],
      If[m===reference,hint["Supplied with the machine"],Row[{status[c,m],hint["Preservation checks"],c["results"][m]["calls"]},Spacer[8]]]},Spacer[14]],
    transitionTable[t,If[h===Null,<|"aux"->noH|>,h]],
    If[h===Null,miss[c,m],
      With[{p=visiblePoint[First[c["base"]]]},
        Column[{
          title[Row[{"Goal and extra conditions     •     Witness  ",mono[p]}]],
          table[{"Condition","Source","At the start","At witness"},
            Prepend[Map[Function[a,{mono[formula[a]],If[baseQ[a],hint["Base"],
              Style[If[m===reference,"Supplied","Added"],Bold,violet]],flag[test[a,initial[t]]],flag[test[a,p]]}],h["clauses"]],
              {mono["L ≤ R"],hint["Goal"],flag[goal[initial[t]]],flag[goal[p]]}]],
          line[hint["The witness uses (s, L, R, H). A failed condition here keeps a dangerous state out of the proof. A guard can make a condition inactive."]]
        },Spacings->.7]]],
    If[new==={},Nothing,Column[{
      title["Additional conditions offered to the prover"],
      table[{"Condition","Origin","In this proof"},Map[Function[a,{mono[formula[a["atom"]]],mono[a["source"]],
        If[h===Null,hint["—"],flag[MemberQ[h["clauses"],a["atom"]]]]}],new]],
      line[hint["A condition used in this proof may be replaceable in another one."]]
    },Spacings->.65]]
  },Spacings->.85]];

(* Paired counts distinguish new coverage from replacing a different win. *)
won[cases_,m_] := Keys[Select[cases,proved[#,m]&]];
coverage[cases_,open_] := Module[{wins,learned,n=Length[cases],button,gap,margin},
  wins=AssociationMap[won[cases,#]&,Keys[methods]];learned=wins["learned"];
  gap=Length[learned]-Max[Length /@ Values[Rest[wins]]];margin=If[gap>=10,mint,apricot];
  button[{},_] := hint["0"];
  button[ids_,m_] := With[{id=First[ids]},Tooltip[jump[Length[ids],open[id,m,"Proof"]&],"Inspect "<>id]];
  Column[{
    title["Which machines received a proof?"],
    line["The base language fails on all 100 test machines. Each method gets four additions, no helper and up to 32 preservation checks. Click a count in teal to inspect the first example."],
    table[{"Method","Closed","Proved","","Excluded","Pending","Learned only","Other only"},
      Table[With[{hits=wins[m],unresolved=Count[Values[cases],c_/;c["results"][m]["status"]==="inconclusive"]},
        {Style[methods[m],Bold,If[m==="learned",violet,navy]],Count[Values[cases],c_/;c["results"][m]["closed"]],button[hits,m],
          bar[Length[hits],n,If[m==="learned",violet,teal]],n-Length[hits]-unresolved,unresolved,
          If[m==="learned","—",button[Complement[learned,hits],"learned"]],
          If[m==="learned","—",button[Complement[hits,learned],m]]}],{m,Keys[methods]}],Center],
    line[hint["Closed counts sets that Z3 found inductive, including large ones. Proved counts short Lean proofs. Pending means the search reached neither a short proof nor an exclusion. The last two columns compare short proofs with Learned for each pair."]],
    box[Row[{"Learned minus best control     ",Style[gap,Bold],"    •    ",
      If[gap>=10,"This meets the target of ten more proofs than every control.",
        "Advancing required ten more short proofs than every control."]}],margin],
    title["What each method adds"],
    table[{"Selection","How it chooses"},
      {{"Learned",Pane["Apply recipes chosen on separate training machines.",485]},
       {"Random / Size order",Pane["Draw among allowed conditions or take the smallest first.",485]},
       {"Random tight / Size tight",Pane["Use the strongest permitted lower bound consistent with 31 observed endpoints for each direction.",485]},
       {"Wider bounds",Pane["Keep the old directions and change only the constants.",485]},
       {"Preimage",Pane["Measure the linear part of the next gap R′ − L′ for each transition.",485]}}],
    line[hint["The machines were selected to defeat the original conditions and have a supplied proof. Coverage describes this selected sample."]]
  },Spacings->.85]];

panel[$Failed,path_] := Column[{Style["Could not load the D2.6 comparison.",Bold,rust],
  line["Keep D26Invention.wl, D25Generated.wl and D24Evolution.wl beside the notebook. Check the matching training and test reports in examples/d2."],mono[path]}];
panel[data_,path_] := Module[{cases,ids,library},
  cases=AssociationThread[(#["task"]["name"]& /@ data["cases"]),data["cases"]];
  ids=Keys[cases];library=data["library"];
  With[{start=First[won[cases,"learned"],First[ids]]},
    DynamicModule[{tab="Comparison",target=start,method="learned"},
      Column[{
        SetterBar[Dynamic[tab],tabs],
        Dynamic[If[MemberQ[{"Comparison","Origins"},tab] || !AssociationQ[cases],"",
          With[{j=First@FirstPosition[ids,target]},
            Row[{hint["Machine"],Button["−",target=ids[[Max[1,j-1]]]],
              Tooltip[InputField[Dynamic[target,Function[z,With[{id=ToUpperCase[StringTrim[z]]},
                If[KeyExistsQ[cases,id],target=id]]]],String,FieldSize->8,ContinuousAction->False],"Enter a test ID and press Return."],
              Button["+",target=ids[[Min[Length[ids],j+1]]]],hint[fraction[j,Length[ids]]],
              Slider[Dynamic[j,Function[z,target=ids[[z]]]],{1,Length[ids],1},ImageSize->130,ContinuousAction->False],
              If[tab==="Library",Nothing,Row[{hint["Proof"],PopupMenu[Dynamic[method],Normal[choices]]},Spacer[8]]]},Spacer[9]]]],
          TrackedSymbols:>{tab,target}],
        Dynamic[Module[{c,open,h},
          If[!AssociationQ[cases],Return["Choose Evaluation → Evaluate Notebook to reload the records."]];
          open=(target=#1;method=#2;tab=#3)&;
          c=cases[target];h=winner[c,method];
          Switch[tab,"Comparison",coverage[cases,open],"Library",libraryView[c,library,open],
            "Origins",origins[cases,library,open],
            "Base failure",failure[c,method],"Proof",proofView[c,method],
            "Word trace",If[h===Null,Column[{hint["Choose a method with a proof or select Supplied."]}],wordTrace[c["task"],h]]]
        ],TrackedSymbols:>{tab,target,method}],
        Tooltip[hint["Read-only comparison     •     Use the driver to replay the proof checks."],path]
      },Spacings->1.05]]]];
D26InventionView[path_String:reportFile] := panel[D26InventionData[path],path];

(* On training machines, check the proposed halfspace over the reals using exact rational arithmetic.
   Both output margins must be nonnegative combinations of the old margins
   and a nonnegative constant, on every row of the table. *)
sufficient[_,None] := False;
sufficient[t_,cut_] := Module[{a=cut[[2]],b=cut[[3]],d=Last[cut],positive},
  positive[{u_,v_,w_}] := With[{m=(u+v)/(a+b)},Min[m,v-m b,w+m d]>=0];
  a+b=!=0 && goal[initial[t]] && test[cut,initial[t]] &&
    AllTrue[t["rows"],Function[r,positive[r[[3]]-r[[2]]] &&
      positive[a r[[2]]+b r[[3]]-{0,0,d}]]]];
rulesFor[t_,lib_,xs_] := generate[t,#["recipe"],xs]& /@ lib;
offered[rules_] := Take[DeleteDuplicatesBy[
  MapIndexed[If[#1===None,Nothing,<|"atom"->#1,"source"->"rule "<>ToString[First[#2]]|>]&,rules],
  #["atom"]&],UpTo[4]];
(* Recompute support, marginal gains and cumulative coverage for the selected
   sequence. The driver additionally replays selection among unused rules. *)
trainCounts[tasks_,lib_] := Module[{rows,n=Length[lib],hits,gain},
  rows=Map[Function[t,Module[{rules=rulesFor[t,lib,visiblePoints[t]],works,keep},
    works=sufficient[t,#]& /@ rules;
    keep=Take[DeleteDuplicatesBy[Select[Range[n],rules[[#]]=!=None&],rules[[#]]&],UpTo[4]];
    {Boole /@ works,SelectFirst[keep,TrueQ[works[[#]]]& ,None]}]],tasks];
  hits=Total[rows[[All,1]]];
  gain=Table[Count[rows[[All,2]],i],{i,n}];
  Transpose[{hits,gain,Accumulate[gain]}]];

(* Explain how a symbolic recipe produces a different inequality per table. *)
derive[t_,r_,xs_] := With[{v=recipeVector[t,r],terms=coordinates[t][[1+r[[1;;2]]]],k=Last[r]},
  With[{values=xs.v,rawv=First[terms]+k Last[terms],a=generate[t,r,xs]},
    Column[{
      title[Row[{"Evaluating  ",mono[recipeName[r]],"  on  ",t["name"]}]],
      Row[{hint["Coefficient rows"],mono[First[terms]],If[k===0,Nothing,Row[{" + (",k,") × ",mono[Last[terms]]}]],
        " = ",mono[rawv],hint["Reduced"],mono[linear[v,{"L","R"}]]},Spacer[6]],
      Which[v==={0,0},hint["The two rows cancel. This recipe offers no measurement."],
        Max[Abs[v]]>4,hint["A reduced coefficient exceeds the allowed magnitude of four."],
        True,Column[{
          Row[{hint["Minimum on 31 endpoints"],Min[values],hint["First word at minimum"],
            mono[digits[samples[[First@FirstPosition[values,Min[values]]]]]],hint["Bound capped at 8"],Min[8,Min[values]]},Spacer[9]],
          box[Which[Min[values]< -8,"No permitted bound fits these endpoints.",
            a===None,"The condition already belongs to the base language.",
            True,Row[{"Proposed condition     ",mono[formula[a]],"      It still needs a proof."}]]]
        },Spacings->.6]]
    },Spacings->.7]]];
libraryView[c_,lib_,open_] := Module[{t=c["task"],xs,rules,news,w,used,describe},
  xs=visiblePoints[t];rules=rulesFor[t,lib,xs];news=added[c,"learned"];w=winner[c,"learned"];
  used=If[w===Null,{},w["clauses"]];
  describe[i_] := With[{a=rules[[i]],src="rule "<>ToString[i]},
    Which[a===None,hint["Skipped"],!MemberQ[Lookup[news,"source"],src],hint["Repeat or full"],
      MemberQ[used,a],Style["Used in proof",Bold,teal],True,Style["Offered",navy]]];
  Column[{
    title["Which generators did training select?"],
    line["Training selected from 325 recipes, one at a time, maximizing new coverage. A recipe combines coefficient rows, dropping constants. An expression like R′(0,1) means the slope of R after bit 1 in state 0. Click a recipe number to work through this machine."],
    line[hint["Hits counts training machines certified with that condition alone plus the goal. Gain counts new ones reached before filling four slots. Total accumulates these gains. The two right columns use the current test machine."]],
    With[{task=t,pointsHere=xs},DynamicModule[{i=1},Column[{
      Pane[table[{"#","Recipe","Hits","Gain","Total","Test condition","Result"},
        Table[With[{q=lib[[j]],n=j,a=rules[[j]]},
          {jump[n,(i=n)&],mono[recipeName[q["recipe"]]],q["hits"],q["gain"],q["covered"],
           If[a===None,hint["—"],mono[formula[a]]],describe[n]}],{j,Length[lib]}]],
        ImageSize->{750,UpTo[245]},Scrollbars->Automatic],
      Row[{hint["Inspect recipe"],SetterBar[Dynamic[i],Range[Length[lib]]]},Spacer[9]],
      Dynamic[derive[task,lib[[i]]["recipe"],pointsHere],TrackedSymbols:>{i}]
    },Spacings->.8]]],
    line[hint["Training tests whether the next gap and the next proposed margin are nonnegative combinations of the current two margins and a constant. The test proof may use additional conditions. Empty slots receive fallback conditions."]],
    jump["Inspect all four offers on this machine",open[t["name"],"learned","Proof"]&]
  },Spacings->.85]];

(* A proof can use several rules. Count a machine once within each row. *)
origins[cases_,lib_,open_] := Module[{source,used,offeredBy,usedBy,example,sources,rows,same},
  source[c_] := Lookup[added[c,"learned"],"source"];
  used[c_] := If[proved[c,"learned"],Lookup[Select[added[c,"learned"],
    MemberQ[winner[c,"learned"]["clauses"],#["atom"]]&],"source",{}],{}];
  offeredBy=source /@ cases;usedBy=used /@ cases;
  example[{}] := hint["—"];
  example[ids_] := With[{id=First[ids]},jump[id,open[id,"learned","Proof"]&]];
  sources=Append[Table["rule "<>ToString[i],{i,Length[lib]}],"fallback"];
  rows=MapThread[Function[{s,r},With[{ids=Keys[Select[usedBy,MemberQ[#,s]&]]},
    {s,mono[r],Length[Select[offeredBy,MemberQ[#,s]&]],Length[ids],example[ids]}]],
    {sources,Append[recipeName /@ Lookup[lib,"recipe"],"Size order"]}];
  same=Count[Values[cases],c_/;Sort[Lookup[added[c,"learned"],"atom"]]===Sort[Lookup[added[c,"preimage"],"atom"]]];
  Column[{
    title["Which additions actually appear in learned proofs?"],
    line["Offered counts machines where the rule supplied one of four new inequalities. Used counts machines where a recorded proof included one. Click an example to see all its conditions."],
    table[{"Source","Recipe","Offered","Used","Example"},rows,Center],
    line[hint["A proof may use several sources. Counting uses tells us where a recipe helped construct this proof. A different proof might replace that recipe."]],
    title["Why compare with the next gap?"],
    line["The first four recipes recover the linear parts of R′ − L′ on the four transitions. Preimage proposes these directly. When fewer than four distinct conditions qualify, the learned policy can try later recipes before falling back on size order."],
    box[Row[{"Learned and Preimage offered the same four inequalities, ignoring order, on ",same," of ",Length[cases]," machines."}]]
  },Spacings->.9]];

(* Reconstruct admissible additions. Python replays the random shuffles. *)
directions=Select[Tuples[Range[-4,4],2],(GCD@@#)===1&];
old=Select[vectors,Last[#]===0&][[All,1;;2]];
bySize[as_] := SortBy[as,{Total[Abs[#]],#}&];
pools[xs_] := Module[{full,tight,wider,first,all},
  all=Table[With[{d=Min[8,Min[xs.v]]},If[d< -8,{},Table[Join[{-1},v,{0,0,b}],{b,d,-8,-1}]]],{v,directions}];
  full=bySize[Select[Flatten[all,1],!baseQ[#]&]];
  tight=bySize[Select[First /@ DeleteCases[all,{}],!baseQ[#]&]];
  wider=Select[full,MemberQ[old,#[[2;;3]]]&];
  first=MaximalBy[#,Last][[1]]& /@ GatherBy[wider,#[[2;;3]]&];
  first=SortBy[first,{Boole[!MemberQ[tight,#]],Total[Abs[#]],#}&];
  <|"full"->full,"tight"->tight,"wider"->DeleteDuplicates[Join[first,wider]]|>];
labeled[atoms_,s_] := (<|"atom"->#,"source"->s|>& /@ atoms);
offersQ[t_,xs_,pool_,lib_,m_,a_] := Module[{main,left,extras},
  If[!MatchQ[a,{Repeated[_Association,{4}]}] || !DuplicateFreeQ[Lookup[a,"atom"]],Return[False]];
  If[MemberQ[{"random","tight_random"},m],Return[AllTrue[a,#["source"]===m&] &&
    ContainsAll[If[m==="random",pool["full"],pool["tight"]],Lookup[a,"atom"]]]];
  main=Switch[m,
    "learned",offered[rulesFor[t,lib,xs]],
    "preimage",labeled[DeleteDuplicates[DeleteCases[Table[generate[t,{j+1,j,-1},xs],{j,2,8,2}],None]],m],
    "threshold",labeled[Take[pool["wider"],UpTo[4]],m],
    _,labeled[Take[If[m==="ordered",pool["full"],pool["tight"]],UpTo[4]],m]];
  left=4-Length[main];
  extras=If[left===0,{},Take[Select[DeleteDuplicates[Join[pool["tight"],pool["full"]]],
    !MemberQ[Lookup[main,"atom",{}],#]&],left]];
  KeySort /@ a===Join[main,labeled[extras,"fallback"]]];
taskQ=OrbitEvolutionLab`D24Evolution`Private`taskQ;
candidateQ=OrbitEvolutionLab`D24Evolution`Private`candidateQ;
proofQ[t_,bs_,h_] := candidateQ[h] && h["aux"]===noH && AllTrue[h["clauses"],#[[4]]===0&] &&
  holds[h,initial[t]] && AllTrue[bs,!holds[h,visiblePoint[#]]&] && AllTrue[points[t,h],holds[h,#]&];
resultQ[t_,bs_,xs_,pool_,lib_,m_,r_] := With[{a=r["added"],h=r["winner"]},
  AssociationQ[r] && offersQ[t,xs,pool,lib,m,a] && logQ[t,r] &&
  Switch[r["status"],"proved",proofQ[t,bs,h] &&
    AllTrue[h["clauses"],baseQ[#] || MemberQ[Lookup[a,"atom"],#]&],
    "inconclusive"|"excluded",h===Null,_,False]];
caseQ[c_,lib_] := Module[{t=c["task"],bs=c["base"],xs,pool},
  If[!taskQ[t] || !ListQ[bs] || Lookup[bs,"aux"]=!=helpers || !AllTrue[bs,obstructionQ[t,#]&] ||
    !proofQ[t,bs,c["reference"]] || !AssociationQ[c["results"]] ||
    Sort[Keys[c["results"]]]=!=Sort[Keys[methods]],Return[False]];
  xs=visiblePoints[t];pool=pools[xs];
  AllTrue[Keys[methods],resultQ[t,bs,xs,pool,lib,#,c["results"][#]]&]];

visible=Select[vectors,Last[#]===0&];
(* A policy can also fail with a direct witness, before any solver call. *)
logQ[t_,r_] := With[{p=r["witness"],l=r["log"],a=Lookup[r["added"],"atom"],m=r["status"]},
  MatchQ[l,{(Null|{0|1,_Integer,_Integer,_Integer,0|1})...}] && r["calls"]===Length[l] &&
  Length[l]<=32 && r["closed"]===MemberQ[l,Null] &&
  Switch[m,"proved",Last[l,None]===Null && Count[l,Null]===2,
    "excluded",!r["closed"],"inconclusive",Count[l,Null]<=1 && (r["closed"] || Length[l]===32),_,False] &&
  If[p===Null,l=!={},
    l==={} && m==="excluded" && MatchQ[p,{0|1,_Integer,_Integer,0}] && goal[p] &&
    AllTrue[a,test[#,p]===True&] && admittedQ[points[t,<|"aux"->noH|>],p,visible] &&
    AnyTrue[Rest[Take[samples,7]],!goal[Fold[next[t,<|"aux"->noH|>,#1,#2]&,p,#]]&]]];
splitQ[cs_,side_] := MatchQ[cs,{__Association}] && Length[cs]===100 &&
  (#["task"]["name"]& /@ cs)===Table[side<>IntegerString[j,10,3],{j,Length[cs]}] &&
  DuplicateFreeQ[Lookup[cs,"family"]] && AllTrue[Lookup[cs,"family"],
    OrbitEvolutionLab`D25Generated`Private`hex[#] &&
    EvenQ[FromDigits[StringTake[#,-1],16]]===(side==="A")&];
trainQ[d_] := With[{cs=d["cases"],lib=d["library"]},
  AssociationQ[d] && d["format"]==="oel.d26.train.v1" && splitQ[cs,"A"] && AllTrue[Lookup[cs,"task"],taskQ] &&
    MatchQ[lib,{__Association}] && Length[lib]<=16 && DuplicateFreeQ[Lookup[lib,"recipe"]] &&
    AllTrue[lib,recipeQ[#["recipe"]] && IntegerQ[#["gain"]] && #["gain"]>0&] &&
    Lookup[d["summary"],{"machines","recipes","slots","max_rules","covered"}]==={Length[cs],325,4,16,Last[lib]["covered"]} &&
    trainCounts[Lookup[cs,"task"],lib]===(Lookup[#,{"hits","gain","covered"}]& /@ lib)];
summary[cs_] := Module[{order=Keys[methods],rows,hits,solved,matched,total,all},
  rows=AssociationMap[Function[m,#["results"][m]& /@ cs],order];
  hits=AssociationMap[Function[m,Pick[(#["task"]["name"]& /@ cs),Lookup[rows[m],"status"],"proved"]],order];
  solved=Length /@ hits;
  matched=AssociationMap[Function[m,<|"gain"->Length[Complement[hits["learned"],hits[m]]],
    "loss"->Length[Complement[hits[m],hits["learned"]]],"net"->solved["learned"]-solved[m]|>],Rest[order]];
  total[k_] := Total[Lookup[#,k]]& /@ rows;
  all=Flatten[Values[Rest[hits]]];
  <|"machines"->Length[cs],"slots"->4,"limit"->32,"margin"->10,"solved"->solved,"paired"->matched,"baseline"->0,
    "closed"->(Count[Lookup[#,"closed"],True]& /@ rows),
    "inconclusive"->(Count[Lookup[#,"status"],"inconclusive"]& /@ rows),"calls"->total["calls"],
    "processes"->(2 Total[Lookup[#,"calls"]]-Count[Lookup[#,"log"],Null,Infinity]& /@ rows),
    "unique"->Complement[hits["learned"],all],
    "original_gate"->AllTrue[{"random","ordered"},matched[#]["net"]>=10&],
    "advance"->AllTrue[Values[matched],#["net"]>=10&]|>];
D26InventionData[path_String:reportFile] := Quiet[Check[Module[{a,r=raw[path],cs},
  If[!AssociationQ[r] || r["format"]=!="oel.d26.test.v1" || !splitQ[r["cases"],"B"],Return[$Failed]];
  a=raw[trainFile];cs=r["cases"];
  If[!AssociationQ[a] || digest[a]=!=r["train_id"] || !trainQ[a] ||
    !AllTrue[cs,caseQ[#,a["library"]]&] || digest[summary[cs]]=!=digest[r["summary"]],Return[$Failed]];
  <|"library"->a["library"],"cases"->cs,"summary"->r["summary"]|>],$Failed]];
End[];
EndPackage[];
