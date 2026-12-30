(* Interactive views of the D2.3 proof memory calibration. Read only local JSON.
   Recorded proof outcomes are replayed separately by the Python driver and Lean. *)
BeginPackage["OrbitEvolutionLab`D2ProofMemory`"];
D2ProofMemoryData::usage = "D2ProofMemoryData[] loads the bundled three-policy run and checks its accounting, chronology and witness words. A path selects another local report.";
D2StrengtheningData::usage = "D2StrengtheningData[] loads the independent strengthening run and checks the step failures, candidates and counts. A path selects another report.";
D2ProofMemoryView::usage = "D2ProofMemoryView[] opens the interactive comparison. Provide the proof memory path and the strengthening path to open a matching pair of reports.";
Begin["`Private`"];

folder = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2"}]];
snapshot = FileNameJoin[{folder,"proof-memory.json"}];
second = FileNameJoin[{folder,"strengthening.json"}];
methods = <|"direct" -> "No memory", "lookup" -> "Earlier proofs", "revisit" -> "Earlier proofs + queue"|>;
symbols = <|"eq" -> "=", "le" -> "≤", "lt" -> "<"|>;
read[path_,valid_] := Quiet[Check[
  If[FileType[path] =!= File || FileByteCount[path] > 32*2^20,$Failed,
    With[{d = Import[path,"RawJSON"]},If[TrueQ[valid[d]],d,$Failed]]],$Failed]];
update[{_,a_,off_,on_},x_,b_] := a x + If[b,on,off];
trace[q_,w_] := FoldList[Function[{p,b},{update[q["left"],First[p],b],update[q["right"],Last[p],b]}],
  First /@ Lookup[q,{"left","right"}],w];
compare[op_,{x_,y_}] := Switch[op,"eq",x === y,"le",x <= y,"lt",x < y];
digits[{}] = "ε";
digits[w_List] := StringJoin[w /. {True -> "1", False -> "0"}];

(* The grid uses complementary increments and starts at (0,k). Match the
   exact parameters before checking a dependency by the pair number. *)
claimQ[q_] := KeyExistsQ[symbols,q["op"]] && IntegerQ[q["pair"]] && q["pair"] > 0 &&
  MatchQ[q["left"],{0,1|2,0|1,0|1}] && MatchQ[q["right"],{_Integer,1|2,0|1,0|1}] &&
  With[{l = q["left"],r = q["right"]},1 <= First[r] <= 6 && l[[3]] =!= l[[4]] &&
    Rest[r] === l[[{2,4,3}]]];
claimsQ[c_] := MatchQ[c,{__Association}] && Length[c] <= 72 &&
  Lookup[c,"seq"] === Range[Length[c]] && AllTrue[c,claimQ] &&
  Length[DeleteDuplicates[Lookup[#,{"pair","op"}]& /@ c]] === Length[c] &&
  Length[DeleteDuplicates[Lookup[c,"pair"]]] === Length[c]/3 ===
    Length[DeleteDuplicates[Lookup[#,{"pair","left","right"}]& /@ c]] ===
    Length[DeleteDuplicates[Lookup[#,{"left","right"}]& /@ c]];

(* In this calibration equality fails at the start. At multiplier one,
   look for k or k+1 preferred digits within the six-bit witness budget.
   Doubling preserves a strict gap and fails direct induction on ≤. *)
initialQ[q_,r_] := With[{op=q["op"],w=r["word"],a=q["left"][[2]],k=q["right"][[1]]},
  If[op === "eq" || (a === 1 && (op === "lt" || k < 6)),
    r["initial"] === "refuted" && w === ConstantArray[q["left"][[4]] === 1,
       Switch[op,"eq",0,"lt",k,"le",k+1]] && !compare[op,Last[trace[q,w]]],
    w === Null && r["initial"] === If[op === "lt","proved","open"]]];
ids[rows_,test_] := Map[#["seq"] &,Select[rows,test]];
summary[rows_] := <|"direct" -> ids[rows,#["initial"] === "proved"&],
  "derived" -> ids[rows,IntegerQ[#["source"]]&],
  "proved" -> ids[rows,IntegerQ[#["closed"]]&],
  "refuted" -> ids[rows,#["initial"] === "refuted"&],
  "open" -> ids[rows,#["initial"] === "open" && #["closed"] === Null&]|>;
linksQ[c_,method_,r_] := Module[{i=r["seq"],source=Null,closed=Null,peer},
  If[!initialQ[c[[i]],r],Return[False]];
  If[r["initial"] === "proved",closed = i];
  If[r["initial"] === "open" && c[[i]]["left"][[2]] === 2 && method =!= "direct",
    peer = SelectFirst[c,#["pair"] === c[[i]]["pair"] && #["op"] === "lt"&];
    If[method === "revisit" || peer["seq"] < i,
      source = peer["seq"];closed = Max[source,i]]];
  {r["source"],r["closed"]} === {source,closed}];
armQ[c_,arm_] := With[{rows=arm["rows"],s=arm["summary"]},
  MatchQ[rows,{__Association}] && Lookup[rows,"seq"] === Range[Length[c]] &&
  AllTrue[rows,linksQ[c,arm["method"],#]&] && AssociationQ[s] &&
  With[{t=summary[rows]},Lookup[s,Keys[t]] === Values[t]]];
validQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.proof-memory.v1" &&
  StringQ[d["plan_id"]] && StringMatchQ[d["plan_id"],RegularExpression["[0-9a-f]{64}"]] &&
  claimsQ[d["claims"]] && MatchQ[d["arms"],{__Association}] &&
  Lookup[d["arms"],"method"] === Keys[methods] && AllTrue[d["arms"],armQ[d["claims"],#]&];
D2ProofMemoryData[path_String:snapshot] := read[path,validQ];

(* The second run sees one weak goal at a time. Validate the alleged
   induction failure by applying the actual updates to its pre-state. *)
autoMethods = <|"guided" -> "Step and start","enumerate" -> "Start alone"|>;
stepQ[q_,s_] := AssociationQ[s] && s["before"] === {0,0} && MemberQ[{True,False},s["bit"]] &&
  s["after"] === MapThread[update[#1,#2,s["bit"]] &,{Lookup[q,{"left","right"}],s["before"]}] &&
  compare["le",s["before"]] && !compare["le",s["after"]];
decision[q_,step_,op_] := Which[
  AssociationQ[step] && compare[op,step["before"]],"state",
  !compare[op,First /@ Lookup[q,{"left","right"}]],"initial",
  op === "lt" && q["left"][[2]] === 2,"proved",
  True,"not_inductive"];
autoRowQ[q_,m_,r_] := With[{s=r["step"],options=r["candidates"]},
  initialQ[q,r] && If[r["initial"] === "refuted",
    s === Null && options === {} && r["selected"] === Null && r["status"] === "refuted",
    If[m === "guided",stepQ[q,s],s === Null] && MatchQ[options,{_Association,_Association}] &&
      Lookup[options,"op"] === {"eq","lt"} &&
      Lookup[options,"outcome"] === (decision[q,s,#]& /@ {"eq","lt"}) &&
      If[Last[options]["outcome"] === "proved",r["selected"] === "lt" && r["status"] === "proved",
        r["selected"] === Null && r["status"] === "open"]]];
autoArmQ[c_,a_] := With[{rows=a["rows"],s=a["summary"]},
  MatchQ[rows,{__Association}] && Lookup[rows,"seq"] === Lookup[c,"seq"] &&
  And @@ MapThread[autoRowQ[#1,a["method"],#2]&,{c,rows}] && AssociationQ[s] &&
  AllTrue[{"proved","refuted","open"},Function[k,s[k] === ids[rows,#["status"] === k&]]] &&
  With[{opts=Flatten[Lookup[rows,"candidates"]]},
    s["candidates"] === Length[opts] && s["attempts"] === Count[opts,x_ /; MemberQ[{"proved","not_inductive"},x["outcome"]]]]];
autoValidQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.strengthening.v1" &&
  StringQ[d["plan_id"]] && StringMatchQ[d["plan_id"],RegularExpression["[0-9a-f]{64}"]] &&
  With[{c=d["claims"],a=d["arms"]},
    MatchQ[c,{__Association}] && Length[c] <= 24 && AllTrue[c,claimQ[#] && #["op"] === "le"&] &&
    AllTrue[Lookup[c,"seq"],IntegerQ[#] && 1 <= # <= 72&] &&
    OrderedQ[Lookup[c,"seq"]] && DuplicateFreeQ[Lookup[c,"seq"]] && DuplicateFreeQ[Lookup[c,"pair"]] &&
    MatchQ[a,{__Association}] && Lookup[a,"method"] === Keys[autoMethods] && AllTrue[a,autoArmQ[c,#]&]];
D2StrengtheningData[path_String:second] := read[path,autoValidQ];
matched[d_,u_] := AssociationQ[u] && u["plan_id"] === d["plan_id"] &&
  Select[d["claims"],#["op"] === "le"&] === u["claims"];

(* Redact sources AND close times before rendering any part of a prefix. *)
prefix[arms_,n_] := Map[Function[rows,
  Map[If[IntegerQ[#["closed"]] && #["closed"] > n,
    Join[#,<|"closed" -> Null,"source" -> Null|>],#]&,Take[rows,n]]],arms];

navy = RGBColor["#19364B"]; teal = RGBColor["#006F6D"]; purple = RGBColor["#58529A"];
rust = RGBColor["#A34318"]; muted = RGBColor["#506675"]; sky = RGBColor["#EEF4F7"];
title[s_] := Style[s,Bold,navy,15]; hint[s_] := Style[s,muted,12];
line[s_] := Pane[s,ImageSize -> 720];
note[s_] := Framed[line[s],FrameStyle -> None,Background -> sky,FrameMargins -> 9];
table[header_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ header],
  Alignment -> {{Left,{Right}},Center},Spacings -> {1.55,.55},Background -> {None,{sky,{White,GrayLevel[.97]}}}];
jump[i_,go_] := Button[Style["#"<>ToString[i],Bold,teal],go[i],Appearance -> "Frameless"];
links[{},_] := hint["None"];
links[indices_,go_] := Row[jump[#,go]& /@ indices,Spacer[10]];
proofBar[s_,limit_] := With[{base=Length[s["direct"]],end=Length[s["proved"]]},
  Graphics[{{sky,Rectangle[{0,0},{limit,1}]},{navy,Rectangle[{0,0},{base,1}]},
    {teal,Rectangle[{base,0},{end,1}]}},ImageSize -> 140,AspectRatio -> 1/10,PlotRangePadding -> 0]];
overview[rows_,go_] := Module[{stats=summary /@ rows,limit,extra},
  limit=Max[1,Length[stats["revisit"]["proved"]]];
  extra=Complement[stats["revisit"]["derived"],stats["lookup"]["derived"]];
  Column[{title["How many claims have proofs so far?"],
    table[{"Policy","Direct","Derived","Proved","Proofs by kind","Refuted","Open"},
      KeyValueMap[Function[{m,s},{methods[m],Length[s["direct"]],Length[s["derived"]],
        Length[s["proved"]],proofBar[s,limit],Length[s["refuted"]],Length[s["open"]]}],stats]],
    Row[{Style["■  Direct induction",Bold,navy],Spacer[18],Style["■  From another proof",Bold,teal]}],
    note["All three policies see the same claims in the same order. The second can reuse an earlier proof. The third also saves open claims and returns to them when a useful proof arrives."],
    title["Which claims benefited from memory?"],
    Grid[{{"Earlier proof available on arrival",links[stats["lookup"]["derived"],go]},
      {"Solved by returning later",links[extra,go]},
      {"Still waiting in the queue",links[stats["revisit"]["open"],go]}},
      Alignment -> Left,Spacings -> {2,.8}],
    line[hint["Select a claim number to inspect its two updates and the source of its proof. Move the slider back to see what was available earlier."]]
  },Spacings -> 1]];
interval[start_,end_,limit_,waiting_] := Graphics[{
    {sky,Rectangle[{0,0},{limit+1,1}]},
    {If[waiting,rust,teal],Thick,Line[{{start,.5},{end,.5}}],PointSize[.045],Point[{start,.5}],
      If[waiting,Nothing,Point[{end,.5}]]}},
    PlotRange -> {{0,limit+1},{0,1}},ImageSize -> 175,AspectRatio -> 1/11,PlotRangePadding -> 0];
queue[rows_,go_,at_] := With[{n=Length[rows],goals=Select[rows,#["initial"] === "open"&]},
  Column[{title["When can we finish a failed induction?"],
    line["Each row starts when direct induction leaves a claim open. An earlier proof closes it immediately. Otherwise the queue waits for a matching proof to arrive."],
    If[goals === {},hint["Direct induction has left no claims open so far."],
      table[{"Goal","Source","Outcome","Time waiting","Steps","Replay"},
        Map[Function[r,With[{i=r["seq"],s=r["source"],pending=r["closed"] === Null},
          With[{t=If[pending,n,r["closed"]]},
            {jump[i,go],If[pending,"—",jump[s,go]],If[pending,Style["Waiting",rust],
               If[t === i,Style["Immediate",teal],Style["Revisited",purple]]],
             interval[i,t,n,pending],t-i,Button["At arrival",at[i]]}]]],goals]]],
    line[hint["Each line spans arrival to resolution, or to the current step for an open claim. A single dot can mean zero waiting time. Use At arrival and then step forward to follow a claim."]]
  },Spacings -> 1]];
rule[{_,a_,off_,on_},var_] := {Row[{a,var," + ",off}],Row[{a,var," + ",on}]};
definition[q_] := table[{"Register","Start","Next on 0","Next on 1"},
  {Join[{"L",First[q["left"]]},rule[q["left"],"L"]],Join[{"R",First[q["right"]]},rule[q["right"],"R"]]}];
outcome[r_] := Which[r["initial"] === "refuted",Style["Refuted",rust],r["closed"] === Null,Style["Open",rust],
  r["source"] === Null,Style["Direct proof",navy],r["closed"] === r["seq"],Style["Earlier proof",teal],
  True,Style["Revisited",purple]];
leanStep[q_] := OpenerView[{"Lean implication reconstructed from the two starting values",
  Style[StringJoin["theorem result (x : Bits) :\n    x.foldl D2Trial0.left (",ToString[First[q["left"]]],
    ") ≤ x.foldl D2Trial0.right (",ToString[First[q["right"]]],") :=\n  Int.le_of_lt (D2Trial0.result x)"],
    FontFamily -> "Menlo",FontSize -> 12,FontColor -> navy]}];
explain[q_,rows_,i_,go_] := With[{r=rows[[i]],used=ids[rows,#["source"] === i&]},
  Which[r["initial"] === "refuted",With[{w=r["word"]},
      Column[{note[Row[{"The input ",Style[digits[w],Bold]," violates the comparison. The symbol ε denotes the empty word."}]],
        table[{"Read","L","R","Comparison holds"},
          MapThread[Join[{#1},#2,{compare[q["op"],#2]}]&,
            {Prepend[Boole /@ w,"Start"],trace[q,w]}]]}]],
    IntegerQ[r["source"]],Column[{note[Row[{"Claim ",jump[r["source"],go]," proves L < R for these same updates and starts. ",
      Style["Int.le_of_lt",Bold,teal]," gives L ≤ R."}]],leanStep[q]},Spacings -> .8],
    r["initial"] === "open",note["No matching proof has arrived. Failing the induction step leaves the original claim open."],
    True,Column[{note["Write g = R − L. The gap starts positive and each bit changes it to 2g + 1 or 2g − 1. If g ≥ 1, both are at least 1. This proves the strict inequality by induction."],
      Row[{"Claims using this proof so far     ",links[used,go]}]},Spacings -> 1]]];
inspect[c_,rows_,i_,go_,at_] := With[{q=c[[i]]},Column[{
    Row[{"Claim   ",PopupMenu[Dynamic[i,go],Range[Length[c]]],Spacer[14],Button["At arrival",at[i]]}],
    title[Row[{"#",i,"     L ",symbols[q["op"]]," R   for every finite bit string"}]],
    definition[q],
    table[{"Policy","Recorded outcome","Source","Closed at"},
      KeyValueMap[Function[{m,a},With[{r=a[[i]]},{methods[m],outcome[r],
        If[IntegerQ[r["source"]],jump[r["source"],go],"—"],If[IntegerQ[r["closed"]],r["closed"],"—"]}]],rows]],
    explain[q,rows["revisit"],i,go]
  },Spacings -> 1]];
(* Pick another gap in the arithmetic display without changing the run. *)
gapTable[q_,g_] := With[{inputs=Lookup[q,{"left","right"}]},
  table[{"Bit","Before (L, R)","After (L, R)","New gap","L ≤ R after","L < R after"},
    Table[With[{p={0,g}},With[{z=MapThread[update[#1,#2,b]&,{inputs,p}]},
      {Boole[b],p,z,Last[z]-First[z],compare["le",z],compare["lt",z]}]],{b,{False,True}}]]];
decisions=<|"initial" -> "Fails at the start","state" -> "Admits the bad state",
  "proved" -> "Induction succeeds","not_inductive" -> "Induction fails"|>;
autoDetail[q_,rows_] := With[{r=First[rows],k=First[q["right"]]},
  If[r["status"] === "refuted",
    Column[{line["A concrete word already refutes this goal. Neither method tried a stronger hypothesis."],
      explain[q,{r},1,Identity]},Spacings -> .8],
    Column[{
      note[Row[{"The actual start is (0, ",k,"). At (0, 0), reading ",Boole[r["step"]["bit"]],
        " gives (1, 0). That breaks the induction step for L ≤ R. A state alone supplies no input word."}]],
      table[Prepend[Values[autoMethods],"Candidate"],
        Table[Prepend[decisions[#["candidates"][[i]]["outcome"]]& /@ rows,
          Row[{"L ",symbols[r["candidates"][[i]]["op"]]," R"}]],{i,2}]],
      If[r["status"] === "proved",Column[{
        line["Both searches prove L < R, which excludes (0, 0). Thus no input reaches that state, and the requested L ≤ R follows."],
        leanStep[q]},Spacings -> .55],line["Neither candidate discharged this goal."]],
      DynamicModule[{g=0},Column[{
        Row[{"Try a gap R − L   ",SetterBar[Dynamic[g],Union[{0,1,k}]],Spacer[14],
          hint["This changes only the calculation below."]}],
        Dynamic[gapTable[q,g],TrackedSymbols :> {g}]
      },Spacings -> .6]]
    },Spacings -> .75]]];
strengthening[$Failed,_] := Column[{title["Strengthening report unavailable"],
  line["The second file is missing, invalid or from another set of claims. The first three views are independent."]}];
strengthening[u_,j_] := With[{q=u["claims"][[j]],a=u["arms"]},
  Column[{title["Can the lab find a stronger hypothesis on its own?"],
    line["Each test starts with one L ≤ R goal and no earlier proofs. Both searches consider equality and strict inequality. Only the first uses the state where induction failed."],
    table[{"Filter","Proved","Refuted","Open","Candidates","Induction tests"},
      Map[Function[v,With[{s=v["summary"]},{autoMethods[v["method"]],Length[s["proved"]],
        Length[s["refuted"]],Length[s["open"]],s["candidates"],s["attempts"]}]],a]],
    note[Column[{Style["The starting values alone rule out equality.",Bold,teal],
      line["Both filters send the same candidates to induction. The failed step gives another reason to reject equality and saves no tests here."]}]],
    With[{a=q["left"][[2]],b=q["left"][[4]],k=q["right"][[1]]},
      Row[{Style[Row[{"#",q["seq"],"     L ≤ R"}],Bold,navy],Spacer[12],"Start (0, ",k,
        "). Multiply each register by ",a,", then add 1 to L on ",b," or to R on ",1-b,"."}]],
    autoDetail[q,Map[#["rows"][[j]]&,a]]
  },Spacings -> .85]];
tabs={"Comparison","Queue","Claim","Strengthening"};
panel[$Failed,_] := Style["Could not load the local proof memory report. Check the file and its recorded proof links.",rust];
panel[d_,u_] := With[{c=d["claims"],records=AssociationThread[Lookup[d["arms"],"method"],Lookup[d["arms"],"rows"]],
    auto=If[matched[d,u],u,$Failed]},
  DynamicModule[{history=c,arms=records,n=Length[c],total=Length[c],selected=1,tab="Comparison",isolated=auto,
      goal=If[auto === $Failed,1,First[FirstPosition[Lookup[First[auto["arms"]]["rows"],"initial"],"open",{1}]]]},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab === "Strengthening",
        If[isolated === $Failed,"",Row[{"Isolated goal   ",PopupMenu[Dynamic[goal],
          MapIndexed[First[#2] -> ("#"<>ToString[#1])&,Lookup[isolated["claims"],"seq"]]]}]],
        Row[{hint["Claims through   "],Button["First",n=1;selected=1],
        Button["−",n=Max[1,n-1];selected=Min[n,selected]],
        Slider[Dynamic[n,Function[k,n=k;selected=Min[k,selected]]],{1,total,1},ImageSize -> 240],
        Button["+",n=Min[total,n+1]],Button["Full run",n=total],Spacer[14],Dynamic[title[Row[{n," / ",total}]]]}]],
        TrackedSymbols :> {tab}],
      Dynamic[Module[{seen=prefix[arms,n],go,at},
        go=Function[j,selected=j;tab="Claim"];
        at=Function[j,n=j;selected=j;tab="Claim"];
        Switch[tab,"Comparison",overview[seen,go],"Queue",queue[seen["revisit"],go,at],
          "Claim",inspect[Take[history,n],seen,Min[n,selected],go,at],
          "Strengthening",strengthening[isolated,goal]]
      ],TrackedSymbols :> {tab,n,selected,goal}],
      hint["Offline report     •     The notebook displays recorded outcomes. Use the driver to replay Lean."]
    },Spacings -> 1.1]]];
D2ProofMemoryView[path_String:snapshot,other_String:second] :=
  panel[D2ProofMemoryData[path],D2StrengtheningData[other]];
End[];
EndPackage[];
