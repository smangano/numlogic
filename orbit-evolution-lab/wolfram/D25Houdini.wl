(* D2.5c. Reconstruct the recorded eliminations using only integer arithmetic.
   The final closure check and the short proof use the external driver. *)
BeginPackage["OrbitEvolutionLab`D25Houdini`"];
D25HoudiniData::usage="D25HoudiniData[] validates the bundled population, D2.5b runs and D2.5c elimination witnesses. The optional argument selects a different D2.5c JSON report for the same machines.";
D25HoudiniView::usage="D25HoudiniView[] opens the read-only D2.5c comparison. Supply a D2.5c JSON path to use a different matching report.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D25Generated.wl"}]];
reportFile=FileNameJoin[{OrbitEvolutionLab`D25Generated`Private`bundle,"houdini.json"}];
methods=OrbitEvolutionLab`D25Generated`Private`methods;
vectors=OrbitEvolutionLab`D25Generated`Private`vectors;
helpers=OrbitEvolutionLab`D25Generated`Private`helpers;
grammatical=OrbitEvolutionLab`D25Generated`Private`grammatical;
proof=OrbitEvolutionLab`D25Generated`Private`proof;
box=OrbitEvolutionLab`D25Generated`Private`box;
jump=OrbitEvolutionLab`D25Generated`Private`jump;
flag=OrbitEvolutionLab`D25Generated`Private`flag;
raw=OrbitEvolutionLab`D25Generated`Private`raw;
digest=OrbitEvolutionLab`D25Generated`Private`digest;
machineID=OrbitEvolutionLab`D25Generated`Private`machineID;
next=OrbitEvolutionLab`D24Evolution`Private`next;
initial=OrbitEvolutionLab`D24Evolution`Private`initial;
holds=OrbitEvolutionLab`D24Evolution`Private`holds;
goal=OrbitEvolutionLab`D24Evolution`Private`goal;
formula=OrbitEvolutionLab`D24Evolution`Private`formula;
test=OrbitEvolutionLab`D24Evolution`Private`test;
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
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
muted=OrbitEvolutionLab`D24Evolution`Private`muted;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;

tabs={"Coverage","Elimination","Short proof","Word trace"};
noH={0,0,0};
targetAtom={-1,-1,1,0,0,0};

(* The goal is already one of the atoms. Each row is a guard, three
   coefficients, a modulus (0 for an inequality) and a bound or residue. *)
atoms=Flatten[Table[Join[{s},v,md],{s,{-1,0,1}},{v,vectors},
  {md,Join[Thread[{0,Range[-2,3]}],Tuples[{{2},{0,1}}],Tuples[{{3},{0,1,2}}]]}],2];
prepare[a_] := With[{m=a[[All,5]],g=a[[All,1]]},
  <|"atoms"->a,"goal"->First@FirstPosition[a,targetAtom],"coeff"->a[[All,2;;4]],
    "rhs"->a[[All,6]],"inequality"->1-Unitize[m],"divisor"->Clip[m,{1,3}],
    "active"->Table[1-Unitize[(g+1) (g-s)],{s,0,1}]|>];
visible=prepare[Select[atoms,#[[4]]===0&]];
extended=prepare[atoms];
(* For inequalities, modulus one contributes zero. A disabled guard cannot fail. *)
fail[p_,x_] := With[{z=p["coeff"].Rest[x]-p["rhs"]},
  p["active"][[1+First[x]]] (p["inequality"] UnitStep[-1-z]+Unitize[Mod[z,p["divisor"]]])];
walk[t_,b_] := Catch[Module[{p=If[b["aux"]===noH,visible,extended],x,y,alive,drop,events},
  alive=1-fail[p,initial[t]];
  If[Total[alive]=!=b["initial"],Throw[$Failed,invalid]];
  events=Table[
    x=Most[w];y=next[t,b,x,Last[w]];
    If[alive[[p["goal"]]]=!=1 || alive.fail[p,x]=!=0,Throw[$Failed,invalid]];
    drop=alive fail[p,y];
    If[Total[drop]===0,Throw[$Failed,invalid]];
    alive-=drop;
    <|"before"->x,"bit"->Last[w],"after"->y,"remaining"->Total[alive],
      "lost"->Pick[p["atoms"],drop,1]|>,{w,b["steps"]}];
  If[b["closed"]=!=(alive[[p["goal"]]]===1) ||
     b["surviving"]=!=If[b["closed"],Total[alive],0] ||
     b["live_id"]=!=If[b["closed"],digest[Pick[p["atoms"],alive,1]],Null],Throw[$Failed,invalid]];
  <|"pool"->Length[alive],"events"->events,"live"->Pick[p["atoms"],alive,1]|>],invalid];

bankQ[b_] := AssociationQ[b] && MemberQ[Prepend[helpers,noH],b["aux"]] &&
  BooleanQ[b["closed"]] && IntegerQ[b["initial"]] && 1<=b["initial"]<=Length[atoms] &&
  IntegerQ[b["surviving"]] && MatchQ[b["steps"],{{0|1,_Integer,_Integer,_Integer,0|1}...}] &&
  Length[b["steps"]]<=b["initial"] && IntegerQ[b["visited"]] && b["visited"]>=0 &&
  MatchQ[b["tests"],{(Null|{0|1,_Integer,_Integer,_Integer,0|1})...}] &&
  If[b["closed"],b["visited"]>0,b["visited"]===0 && b["tests"]==={}];
altQ[alt_,live_,k_] := AssociationQ[alt] && IntegerQ[alt["visited"]] && alt["visited"]>0 &&
  MatchQ[alt["tests"],{{0|1,_Integer,_Integer,_Integer,0|1}...,Null}] &&
  With[{h=alt["winner"]},AssociationQ[h] && h["aux"]===noH &&
    ListQ[h["clauses"]] && k<Length[h["clauses"]]<=4 && h["clauses"]===Union[h["clauses"]] &&
    !MemberQ[h["clauses"],targetAtom] && ContainsAll[live,h["clauses"]]];
caseQ[c_,r_] := Module[{bs=r["banks"],h=r["winner"],t=c["task"],verified},
  If[!AssociationQ[r] || r["task"]=!=machineID[c] || r["lower"]=!=c["size"] ||
     !grammatical[h] || Length[h["clauses"]]=!=r["lower"] || !holds[h,initial[t]] ||
     !MatchQ[bs,{__Association}] || !AllTrue[bs,bankQ] || First[bs]["aux"]=!=noH ||
     Length[bs]>1+Length[helpers] || Lookup[bs,"aux"]=!=Take[Prepend[helpers,noH],Length[bs]] ||
     !Last[bs]["closed"] || Last[Last[bs]["tests"],None]=!=Null ||
     !FreeQ[Lookup[Most[bs],"tests",{}],Null] || Count[Last[bs]["tests"],Null]=!=1 ||
     (h["aux"]=!=noH && h["aux"]=!=Last[bs]["aux"]),Return[False]];
  verified=walk[t,#]& /@ bs;
  FreeQ[verified,$Failed] && ContainsAll[Last[verified]["live"],h["clauses"]] &&
    If[First[bs]["closed"] && h["aux"]=!=noH,
      altQ[r["alternative"],First[verified]["live"],r["lower"]],r["alternative"]===Null]];
summary[rows_] := Module[{bs=Flatten[Lookup[rows,"banks"]],extras=DeleteCases[Lookup[rows,"alternative"],Null]},
  <|"machines"->Length[rows],"sizes"->Counts[ToString /@ Lookup[rows,"lower"]],
    "visible_closed"->Count[First[#["banks"]]["closed"]& /@ rows,True],
    "visible_short"->Count[Lookup[Lookup[rows,"winner"],"aux"],noH],
    "banks"->Length[bs],"closed"->Count[Lookup[bs,"closed"],True],
    "eliminations"->Total[Length /@ Lookup[bs,"steps"]],
    "reduction_checks"->Total[Length /@ Lookup[bs,"tests"]],"visited"->Total[Lookup[bs,"visited"]],
    "alternatives"->Counts[ToString[Length[#["winner"]["clauses"]]]& /@ extras],
    "alternative_checks"->Total[Length /@ Lookup[extras,"tests",{}]]|>];
D25HoudiniData[path_String:reportFile] := Quiet[Check[Module[{d,r=raw[path],cs,rows},
  If[!AssociationQ[r] || r["format"]=!="oel.d25c.houdini.v1",Return[$Failed]];
  d=OrbitEvolutionLab`D25Generated`D25GeneratedData[];
  If[d===$Failed || r["corpus_id"]=!=d["report"]["corpus_id"],Return[$Failed]];
  cs=Select[d["population"]["cases"],#["split"]==="test"&];rows=r["cases"];
  If[!MatchQ[rows,{__Association}] || Lookup[rows,"task"]=!=(machineID /@ cs) ||
    !(And@@MapThread[caseQ,{cs,rows}]) || digest[summary[rows]]=!=digest[r["summary"]],Return[$Failed]];
  <|"test"->cs,"earlier"->d["report"]["runs"],"results"->rows|>],$Failed]];

(* Each D2.5b policy gets credit once per test machine if either run won. *)
solvedBy[earlier_] := Map[Function[rs,Union[Lookup[Select[rs,IntegerQ[#["first"]]&],"task",{}]]],
  GroupBy[earlier,#["method"]&]];
coverage[solved_,rows_,pools_,open_] := Module[{earlier,noHelper,shortNoHelper,ids,row,inspect},
  ids=Keys[rows];earlier=Union@@Values[solved];
  noHelper=Keys[Select[rows,First[#["banks"]]["closed"]&]];
  shortNoHelper=Keys[Select[rows,#["winner"]["aux"]===noH&]];
  row[label_,hits_,color_] := With[{n=Length[hits]},Join[{Style[label,Bold,color]},
    Table[Length[Intersection[hits,pools[k]]],{k,3}],{fraction[n,Length[ids]],bar[n,Length[ids],color]}]];
  inspect[set_,tab_] := If[set==={},hint["—"],With[{id=First[set]},jump[id,open[id,tab]&]]];
  Column[{
    title["Which machines received proofs?"],
    line["Count each machine once per method. The first three columns group machines by how many extra conditions the shortest proof needs in the D2.4 language."],
    table[{"Method","One","Two","Three","Machines",""},Join[
      Table[row[methods[m],solved[m],navy],{m,Keys[methods]}],{
      row["Any earlier method",earlier,violet],
      row["Houdini + reduction",ids,teal]}],Center],
    line[hint["Earlier methods had two runs of 80 proposals each. Houdini starts with every available condition and uses a separate search for a short proof. These methods have different budgets."]],
    title["What role does the helper H play?"],
    table[{"Result","Machines","Example"},{
      {"Shortest proof found without H",Length[shortNoHelper],inspect[shortNoHelper,"Short proof"]},
      With[{names=Complement[noHelper,shortNoHelper]},
        {"Using H shortens the proof",Length[names],inspect[names,"Short proof"]}],
      {"The goal was eliminated without H",Length[ids]-Length[noHelper],inspect[Complement[ids,noHelper],"Elimination"]}}],
    box[Row[{"Z3 found a closed set without H for ",Length[noHelper]," machines. Lean checked a short proof for all ",Length[ids],". Every machine was generated with a proof in this language."}],mint],
    line[hint["An atom is one condition. A closed set means all its conditions hold initially and, together, imply that they hold after either input bit. The goal L ≤ R counts as one atom during elimination."]]
  },Spacings->.9]];

label[c_] := title[Row[{machineID[c],"     •     Minimum ",c["size"],If[c["size"]===1," extra clause"," extra clauses"]}]];
actor[b_] := If[b["aux"]===noH,"No helper",
  Row[{"H′ on 0   ",helper[b,0],"     H′ on 1   ",helper[b,1]}]];
progress[b_,w_,j_] := Module[{ns=Prepend[Lookup[w["events"],"remaining",{}],b["initial"]],path,n},
  n=Length[ns]-1;path=Transpose[{Range[0,n],ns}];
  Graphics[{{teal,AbsoluteThickness[2.3],Line[path],PointSize[.012],Point[path]},
    {rust,PointSize[.023],Point[path[[j+1]]]}},
    PlotRange->{{0,Max[1,n]},{0,b["initial"]}},PlotRangePadding->Scaled[.04],
    Frame->True,FrameStyle->muted,FrameLabel->{"Recorded eliminations","Atoms left"},
    GridLines->Automatic,GridLinesStyle->GrayLevel[.91],ImageSize->670,AspectRatio->.24]];
event[e_] := Module[{x=e["before"],y=e["after"],rejected=e["lost"]},
  Column[{
    Row[{title[Row[{"Read ",e["bit"],"     •     ",Length[rejected]," conditions fail"}]],
      hint[Row[{e["remaining"]," left after this step"}]]},Spacer[22]],
    table[{"","State","L","R","H","L ≤ R"},{
      Join[{"Before"},x,{flag[goal[x]]}],Join[{"After"},y,{flag[goal[y]]}]},Center],
    Pane[table[{"Removed condition","Before","After"},Map[Function[a,
      {mono[If[a===targetAtom,"L ≤ R    (goal)",formula[a]]],
       If[test[a,x]===None,hint["Guard off"],flag[test[a,x]]],flag[test[a,y]]}],
      SortBy[rejected,If[#===targetAtom,0,1]&]]],ImageSize->{740,UpTo[118]},Scrollbars->Automatic],
    line[hint["Before the step, every remaining condition holds. The state need not occur on an actual run. One such step rules out every condition that fails after it, even in combination with other survivors."]]
  },Spacings->.65]];
elimination[c_,r_] := With[{t=c["task"],banks=r["banks"]},Column[{
  label[c],
  DynamicModule[{i=1},Column[{
    Row[{hint["Attempt"],PopupMenu[Dynamic[i],MapIndexed[First[#2]->Row[{First[#2],"    ",actor[#1]}]&,banks]],
      If[Length[banks]>1,Button["Proof attempt",i=Length[banks]],Nothing]},Spacer[12]],
    Dynamic[With[{b=banks[[i]]},With[{w=walk[t,b]},With[{n=Length[b["steps"]]},
      DynamicModule[{j=If[n===0,0,1]},Column[{
        Row[{hint["Available"],w["pool"],hint["True at start"],b["initial"],
          hint["Eliminations"],n,hint["Short candidates visited"],b["visited"]},Spacer[10]],
        box[Which[!b["closed"],"The last step removes the goal. No conjunction in this attempt’s language proves it. A different choice of helper can still work.",
          i<Length[banks],"Z3 found a closed set, but reduction did not find a proof at the lower bound with this helper.",
          True,Row[{"Z3 accepted the ",b["surviving"]," remaining atoms together. Reduction selected ",
            r["lower"],If[r["lower"]===1," extra condition for Lean."," extra conditions for Lean."]}]],If[b["closed"],mint,apricot]],
        If[n===0,hint["No deletion was needed."],
          Row[{Button["First",j=1],Button["−",j=Max[1,j-1]],Slider[Dynamic[j],{1,Max[n,2],1},ImageSize->220,Enabled->(n>1)],
            Button["+",j=Min[n,j+1]],Button["Last",j=n],Dynamic[fraction[j,n]]},Spacer[9]]],
        Dynamic[Column[{progress[b,w,j],If[j===0,Nothing,event[w["events"][[j]]]]},Spacings->.7],
          TrackedSymbols:>{j}]
      },Spacings->.9]]]]],TrackedSymbols:>{i}]
  },Spacings->.9]]
},Spacings->.9]];

compare[w_,ref_,Null] := Column[{
  table[{"Short proof","Supplied proof"},{{Pane[proof[w],325],Pane[proof[ref],325]}}],
  box[If[Lookup[w,{"clauses","aux"}]===Lookup[ref,{"clauses","aux"}],
    "The solver recovered the supplied formula. It received the machine table alone.",
    "The two formulas differ in syntax. They may still describe the same set of states. The solver received the machine table alone."]]}];
compare[w_,ref_,a_Association] := With[{alt=a["winner"]},Column[{
  table[{"Short proof","Supplied proof","Without H"},{Pane[proof[#],218]& /@ {w,ref,alt}}],
  box[If[Length[alt["clauses"]]===4,
    "Without H this machine needs four extra clauses, exceeding the original three-clause limit. Lean checked this longer proof separately.",
    "Without H the shortest proof uses three extra clauses. Lean checked that longer proof separately."]]}]];
short[c_,r_,prior_] := With[{w=r["winner"],b=Last[r["banks"]],t=c["task"],ref=c["reference"]},
  Column[{
    label[c],
    Row[{hint["Start    (s, L, R)"],mono[t["start"]],hint["H = 0"],hint["Proof attempt"],Length[r["banks"]]},Spacer[10]],
    transitionTable[t,w],
    line[hint["The table uses the short proof’s update for H. The helper follows the input bits. The registers L and R evolve independently of H."]],
    compare[w,ref,r["alternative"]],
    title["From a closed set to a short proof"],
    Row[{hint["Survivors including the goal"],b["surviving"],hint["Conjunctions visited"],b["visited"],
      hint["Extra clauses used"],Length[w["clauses"]]},Spacer[9]],
    line["A failed induction step forces a stronger conjunction to exclude its starting point. Reduction tries survivors that exclude it until a small set works. The large set need not be the shortest proof."],
    line[hint["The D2.5b finite check rules out smaller conjunctions in the fixed grammar. Lean verifies the small proof for all finite inputs. It does not check the minimum or the elimination history."]],
    Row[{hint["D2.5b policies that solved this machine"],With[{names=Keys@Select[prior,MemberQ[#,machineID[c]]&]},
      If[names==={},Style["None",Bold,rust],Row[Lookup[methods,names],", "]]]},Spacer[10]]
  },Spacings->.9]];

wordTrace[c_,r_] := With[{t=c["task"],proofs=If[r["alternative"]===Null,
    {r["winner"],c["reference"]},{r["winner"],c["reference"],r["alternative"]["winner"]}]},
  Column[{label[c],DynamicModule[{bits="0101",choice=1},Column[{
    SetterBar[Dynamic[choice],Take[{1->"Short proof",2->"Supplied proof",3->"Without H"},Length[proofs]]],
    Row[{hint["Input bits"],InputField[Dynamic[bits],String,FieldSize->24,ContinuousAction->True],
      Button["Empty ε",bits=""],Button["0",bits="0"],Button["1",bits="1"],Button["0101",bits="0101"]},Spacer[7]],
    Dynamic[With[{h=proofs[[choice]]},Column[{proof[h],wordView[t,h,bits]},Spacings->.9]],
      TrackedSymbols:>{choice,bits}]
  },Spacings->.9]],line[hint["Read the input from left to right. Both proofs follow the same run. Only the auxiliary register and the conditions being tested can change."]]},Spacings->.9]];

panel[$Failed,path_] := Column[{Style["Could not load the Houdini comparison.",Bold,rust],
  line["Keep the notebook with D25Houdini.wl, D25Generated.wl and D24Evolution.wl. Check the generated population, earlier searches and Houdini report using the driver."],mono[path]}];
panel[data_,path_] := Module[{entries,rows,prior,pools},
  entries=AssociationThread[machineID /@ data["test"],data["test"]];
  rows=AssociationThread[Lookup[data["results"],"task"],data["results"]];
  prior=solvedBy[data["earlier"]];
  pools=GroupBy[data["test"],#["size"]&,machineID /@ #&];
  With[{start=First[pools[3]]},DynamicModule[{tab="Coverage",target=start,k=3},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Coverage" || !AssociationQ[rows],"",
        With[{pool=pools[k]},With[{j=First@FirstPosition[pool,target]},
          Row[{hint["Minimum"],SetterBar[Dynamic[k,Function[z,k=z;target=First[pools[k]]]],{1,2,3}],
            hint["Machine"],Button["−",target=pool[[Max[1,j-1]]]],
            Tooltip[InputField[Dynamic[target,Function[z,With[{id=ToUpperCase[StringTrim[z]]},
               If[KeyExistsQ[entries,id],target=id;k=entries[id]["size"]]]]],String,FieldSize->7,ContinuousAction->False],
              "Enter a held-out machine ID and press Return."],
            Button["+",target=pool[[Min[Length[pool],j+1]]]],hint[fraction[j,Length[pool]]],
            Slider[Dynamic[j,Function[z,target=pool[[z]]]],{1,Length[pool],1},ImageSize->135,ContinuousAction->False]},Spacer[9]]]]],
        TrackedSymbols:>{tab,target,k}],
      Dynamic[Module[{open,c,r},
        If[!AssociationQ[rows],Return["Choose Evaluation → Evaluate Notebook to reload the tables."]];
        open=(target=#1;k=entries[target]["size"];tab=#2)&;
        c=entries[target];r=rows[target];
        Switch[tab,"Coverage",coverage[prior,rows,pools,open],
          "Elimination",elimination[c,r],"Short proof",short[c,r,prior],"Word trace",wordTrace[c,r]]
      ],TrackedSymbols:>{tab,target}],
      Tooltip[hint["Offline records     •     Lean checked the bundled proofs. Replay edited records separately."],path]
    },Spacings->1.1]]]];
D25HoudiniView[path_String:reportFile] := panel[D25HoudiniData[path],path];
End[];
EndPackage[];
