(* Offline D2.3 counterexample experiment. Use only the four integer update
   parameters for a trace. Imported claims and source text remain inert. *)
BeginPackage["OrbitEvolutionLab`D2Counterexamples`"];
D2CounterexamplesView::usage = "D2CounterexamplesView[] explores the saved experiment. D2CounterexamplesView[path] reads another local JSON report.";
D2CounterexamplesData::usage = "D2CounterexamplesData[] returns the bundled report after checking its layout, links, totals and witness arithmetic. Supply a local path to load a different report.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","counterexamples.json"}]];
names = <|"none" -> "No filter", "same" -> "Same expressions", "shared" -> "Shared words",
  "fixed" -> "Short words", "producer" -> "Proofs only"|>;
fixed = {{},{False},{True}};
relations = <|"eq" -> "=", "le" -> "≤", "lt" -> "<"|>;
test[op_,x_,y_] := Switch[op,"eq",x === y,"le",x <= y,"lt",x < y];
wordQ[w_] := MatchQ[w,{(True|False)...}] && Length[w] <= 64;
digits[w_] := StringJoin[w /. {True -> "1", False -> "0"}];
wordText[w_] := If[w === {},"ε",digits[w]];
trace[{seed_,a_,b_,c_},w_] := FoldList[a #1 + If[#2,c,b] &,seed,w];
values[q_,w_] := Last[trace[#,w]] & /@ Lookup[q,{"left","right"}];
failsQ[q_,w_] := !test[q["op"],Sequence @@ values[q,w]];
natQ[x_] := IntegerQ[x] && x >= 0;
checkedQ[r_] := MemberQ[{"proved","refuted"},r["status"]];
sourceQ[r_] := IntegerQ[r["source"]];
crossQ[c_,r_] := sourceQ[r] && c[[r["seq"]]]["pair"] =!= c[[r["source"]]]["pair"];
(* The trace shown to the reader must describe the supplied D2.1 program,
   even when the two expressions happen to give the same value on a witness. *)
matchesFold[q_,name_,i_] := With[{spec = q[name],law = q["claim"]["law"]},
  AssociationQ[law] && MatchQ[law["defs"],{_Association,_Association}] &&
  MatchQ[law["body"],{_String,_List,_List}] && First[law["body"]] === q["op"] &&
  law["body"][[i+1]] === {"fold",{"input"},{"int",spec[[1]]},name} &&
  Lookup[law["defs"][[i]],{"name","params","body"}] ===
    {name,{{"u","int"},{"b","bool"}},
      {"add",{"mul",{"int",spec[[2]]},{"var","u"}},{"if",{"var","b"},{"int",spec[[4]]},{"int",spec[[3]]}}}}];
claimQ[q_] := AssociationQ[q] && KeyExistsQ[relations,q["op"]] && IntegerQ[q["pair"]] && q["pair"] > 0 &&
  AssociationQ[q["claim"]] && AllTrue[Lookup[q,{"left","right"}],MatchQ[#,{_Integer,_Integer,_Integer,_Integer}] &] &&
  matchesFold[q,"left",1] && matchesFold[q,"right",2];
claimsQ[c_] := MatchQ[c,{__Association}] && Length[c] <= 72 && Lookup[c,"seq"] === Range[Length[c]] && AllTrue[c,claimQ] &&
  Max[Lookup[c,"pair"]] <= Length[c] &&
  Length[DeleteDuplicates[Lookup[c,"pair"]]] ===
    Length[DeleteDuplicates[Lookup[#,{"pair","left","right"}]& /@ c]] ===
    Length[DeleteDuplicates[Lookup[#,{"left","right"}]& /@ c]];
(* Reconstruct the ordered pool from the reported refutations. A later
   filter gets no credit for an earlier word it did not test. *)
screenQ[c_,m_,a_,r_] := Module[{i = r["seq"],pool,hit},
  pool = Switch[m,
    "same"|"shared",DeleteDuplicatesBy[Select[Take[a,i-1],#["status"] === "refuted" &&
        (m === "shared" || c[[#["seq"]]]["pair"] === c[[i]]["pair"]) &],#["word"] &],
    "fixed", (<|"word" -> #,"seq" -> Null|>& /@ fixed),_,{}];
  hit = SelectFirst[Range[Length[pool]],failsQ[c[[i]],pool[[#]]["word"]]&,None];
  If[hit === None, r["status"] =!= "screened" && r["source"] === Null && r["tests"] === Length[pool],
     r["status"] === "screened" && r["tests"] === hit && r["source"] === pool[[hit]]["seq"] &&
       r["word"] === pool[[hit]]["word"]]];
rowQ[c_,m_,a_,r_] := With[{i = r["seq"],w = r["word"],s = r["status"]},
  MemberQ[{"proved","refuted","screened","open","unsubmitted"},s] &&
  AllTrue[Lookup[r,{"lean_us","elapsed_us","tests"}],natQ] && r["elapsed_us"] >= r["lean_us"] &&
  (checkedQ[r] === (r["lean_us"] > 0)) &&
  (s =!= "unsubmitted" || m === "producer") && (m =!= "producer" || s =!= "refuted") &&
  screenQ[c,m,a,r] &&
  If[w === Null, MemberQ[{"proved","open"},s] && r["left"] === Null && r["right"] === Null,
    wordQ[w] && !MemberQ[{"proved","open"},s] && values[c[[i]],w] === Lookup[r,{"left","right"}] &&
      failsQ[c[[i]],w]]];

totals[c_,a_] := With[{proofs = Lookup[Select[a,#["status"] === "proved"&],"seq",{}],
    hits = Select[a,sourceQ],sum = Function[k,Total[Lookup[a,k]]]},
  With[{cross = Count[hits,r_ /; crossQ[c,r]]},
    <|"proposals" -> Length[a], "proofs" -> proofs, "lean_calls" -> Count[a,_?checkedQ],
      "refuted" -> Count[Lookup[a,"status"],"refuted"],
      "screened" -> Count[Lookup[a,"status"],"screened"],"cross" -> cross,"same" -> Length[hits]-cross,
      "first_proof" -> If[proofs === {},Null,First[proofs]],
      "calls_to_first" -> If[proofs === {},Null,Count[Take[a,First[proofs]],_?checkedQ]],
      "tests" -> sum["tests"],"elapsed_us" -> sum["elapsed_us"],"lean_us" -> sum["lean_us"]|>]];
armQ[c_,arm_] := With[{a = arm["rows"],m = arm["method"],s = arm["summary"]},
  MatchQ[a,{__Association}] && Lookup[a,"seq"] === Range[Length[c]] &&
  AllTrue[a,rowQ[c,m,a,#]&] && AssociationQ[s] &&
  With[{v = totals[c,a]}, Lookup[s,Keys[v]] === Values[v]]];
validQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.counterexamples.v1" &&
  StringQ[d["plan_id"]] && StringMatchQ[d["plan_id"],RegularExpression["[0-9a-f]{64}"]] &&
  claimsQ[d["claims"]] && MatchQ[d["arms"],{__Association}] &&
  Sort[Lookup[d["arms"],"method"]] === Sort[Keys[names]] && AllTrue[d["arms"],armQ[d["claims"],#]&];
D2CounterexamplesData[path_String:snapshot] := Quiet[Check[
  If[FileType[path] =!= File || FileByteCount[path] > 32*2^20, $Failed,
    With[{d = Import[path,"RawJSON"]},If[TrueQ[validQ[d]],d,$Failed]]],$Failed]];

navy = RGBColor["#19364B"]; teal = RGBColor["#006F6D"]; rust = RGBColor["#AA471C"];
indigo = RGBColor["#52508F"]; muted = RGBColor["#506675"]; sky = RGBColor["#EEF4F7"];
title[s_] := Style[s,Bold,navy,15]; hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily -> "Menlo",navy,12]; line[s_] := Pane[s,ImageSize -> 735];
notice[s_] := Framed[line[s],FrameStyle -> None,Background -> sky,FrameMargins -> 9];
table[header_,body_] := Grid[Prepend[body,Style[#,Bold,navy,12]& /@ header],
  Alignment -> {{Left,{Right}},Center}, Spacings -> {1.5,.55},
  Background -> {None,{sky,{White,GrayLevel[.97]}}}];
seconds[t_] := NumberForm[N[t/10^6],{8,3}, NumberPadding -> {"","0"}];
short[n_] := If[IntegerLength[n] <= 12,n,Tooltip[ScientificForm[N[n],3],n]];
place[Null] = "—"; place[i_Integer] := i;
jump[i_,go_,w___] := Button[Style["#"<>ToString[i],Bold,teal],go[i,w],Appearance -> "Frameless"];
bar[value_,max_,color_] := Graphics[{{sky,Rectangle[{0,0},{1,1}]},
  {color,Rectangle[{0,0},{N[value/Max[max,1]],1}]}},AspectRatio -> 1/9,ImageSize -> 100,PlotRangePadding -> 0];
status[r_] := With[{s = r["status"]},
  Style[Switch[s,"screened","Filtered","proved","Recorded proof","refuted","Recorded refutation",
    "unsubmitted","Withheld","open","Open"], Bold, Switch[s,"screened",indigo,"proved",teal,"refuted",rust,_,muted],12]];
explain = <|"none" -> "Every checkable proof and refutation goes to Lean.",
  "same" -> "Reuse a word only for the same two updates and starting values. The comparison may change.",
  "shared" -> "Try earlier counterexamples on any new pair of expressions over finite words.",
  "fixed" -> "Try the empty word ε and the one-bit words 0 and 1, without learning from earlier claims.",
  "producer" -> "Send proofs to Lean. Withhold the producer’s proposed counterexamples."|>;

overview[c_,arms_,n_] := Module[{stats,all,times},
  stats = Map[totals[c,Take[#,n]]&,arms];
  all = Values[stats]; times = Max[Lookup[all,"elapsed_us"]];
  Column[{
    title["How much work did the same proposals require?"],
    line["Each row processes the same prefix. A filter can save a Lean submission. The last method also changes how much evidence is checked."],
    table[{"Method","Tests","Filtered","Lean calls","To first proof","Refutations","Proofs"},
      KeyValueMap[Function[{m,s},{names[m],s["tests"],s["screened"],s["lean_calls"],
        place[s["calls_to_first"]],s["refuted"],Length[s["proofs"]]}],stats]],
    table[{"Method","Lean (s)","Total (s)","Elapsed time","Same pair","New pair"},
      KeyValueMap[Function[{m,s},{names[m],seconds[s["lean_us"]],seconds[s["elapsed_us"]],
        bar[s["elapsed_us"],times,If[m === "shared",teal,muted]],s["same"],s["cross"]}],stats]],
    line[hint["Tests are preliminary word checks. To first proof counts Lean calls. Refutations are checked by Lean. Same pair and New pair count filters credited to an earlier counterexample. Timings come from the saved run."]],
    notice[If[SameQ @@ Lookup[all,"proofs"],
      Row[{"All five methods report the same ",Length[First[all]["proofs"]]," proved claims through this point."}],
      Style["The reported proof sets differ. Inspect individual claims before comparing speed.",rust]]],
    OpenerView[{"Methods",Column[KeyValueMap[Function[{m,s},line[Row[{Style[names[m]<>"   ",Bold],s}]]],explain]]}]
  },Spacings -> 1]];

update[a_,b_] := Row[{a," u ",If[b < 0,"− ","+ "],Abs[b]}];
stepRow[label_,{seed_,a_,b_,z_}] := {label,seed,update[a,b],update[a,z]};
wordLabel[Null] = "—";
wordLabel[w_List] := mono[If[Length[w] > 14,Tooltip[StringTake[digits[w],12]<>"…",digits[w]],wordText[w]]];
brief[Null] = "—";
brief[r_Association] := If[r["word"] === Null,"—",Row[{short[r["left"]]," vs ",short[r["right"]]}]];
relation[q_,x_,y_] := Row[{short[x]," ",relations[q["op"]]," ",short[y]}];
definition[q_] := table[{"Update","Start","Next on 0","Next on 1"},
  {stepRow["Left",q["left"]],stepRow["Right",q["right"]]}];
claim[c_,arms_,i_,go_,copy_] := With[{q = c[[i]]},
  Column[{
    title[Row[{"Claim #",i,Spacer[18],"Left ",relations[q["op"]]," Right for every word",Spacer[20],hint["Pair "<>ToString[q["pair"]]]}]],
    definition[q],
    line[hint["Each side starts with its own integer. For the next bit, substitute that side’s current value for u."]],
    table[{"Method","Decision","Tests","Word","Values","Source"},
      KeyValueMap[Function[{m,a},With[{r = a[[i]]},
        {names[m],status[r],r["tests"],
         If[ListQ[r["word"]],Button[wordLabel[r["word"]],copy[r["word"]],Appearance -> "Frameless"],"—"],
         brief[r],If[sourceQ[r],jump[r["source"],go,r["word"]],"—"]}]],arms]],
    line[hint["Choose a source to see its earlier refutation. Click a word to trace both updates below. The dash means there is no recorded value."]],
    OpenerView[{"Claim in the program language",Pane[mono[ExportString[q["claim"],"RawJSON","Compact" -> False]],
      ImageSize -> {695,UpTo[190]},Scrollbars -> Automatic]}]
  },Spacings -> .75]];
(* The editable input consists only of literal 0/1 characters. Preserve all
   leading and trailing zeros, and distinguish a blank string from "0". *)
traceView[q_,s_] := Module[{w,x,y,result,ok},
  If[!StringQ[s] || StringLength[s] > 64 || !StringMatchQ[s,RegularExpression["[01]*"]],
    Return[Style["Enter up to 64 bits. Leave the field blank for ε.",rust]]];
  w = (# === "1"& /@ Characters[s]);
  x = trace[q["left"],w]; y = trace[q["right"],w];
  result = relation[q,Last[x],Last[y]]; ok = test[q["op"],Last[x],Last[y]];
  Column[{notice[Row[{result,Spacer[20],If[ok,
     Style["This word passes. Other words could still fail.",teal,Bold],
     Style["This word is a counterexample.",rust,Bold]]}]],
    Pane[table[{"Step","Bit","Left","Right","Comparison so far"},
      Table[{j-1,If[j === 1,"Start",Boole[w[[j-1]]]],short[x[[j]]],short[y[[j]]],
        test[q["op"],x[[j]],y[[j]]]}, {j,Length[x]}]],
       ImageSize -> {735,UpTo[170]},Scrollbars -> Automatic]},Spacings -> .55]];

(* Credit only the source recorded by the run. A previous word could have
   worked at other proposals without ever being reached by the filter. *)
reuseRow[c_,a_,r_,go_] := With[{hits = Select[a,#["source"] === r["seq"]&]},
  {jump[r["seq"],go,r["word"]],wordLabel[r["word"]],c[[r["seq"]]]["pair"],Length[hits],
    Count[hits,h_ /; crossQ[c,h]],
    If[hits === {},"—",Pane[Grid[Partition[jump[#["seq"],go,r["word"]]& /@ hits,UpTo[5]]],
      ImageSize -> {196,UpTo[90]},Scrollbars -> Automatic]]}];
ledger[c_,a_,n_,go_] := With[{past = Take[a,n]},
  With[{sources = Select[past,#["status"] === "refuted"&]},
    Column[{title["Which earlier words did the filter use?"],
      line["Each row begins with a Lean refutation. Follow its number or one of the later claims it removed. A new pair changes at least one update or starting value."],
      If[sources === {},hint["No refutations recorded yet."],
        Pane[table[{"Source","Word","Pair","Uses","New pair","Later claims"},
          reuseRow[c,past,#,go]& /@ sources],ImageSize -> {735,UpTo[345]},Scrollbars -> Automatic]],
      line[hint["A claim removed by the filter credits one source. Zero uses means the run did not credit this particular refutation."]]
    },Spacings -> .9]]];
firstTransfer[c_,arms_,n_] := SelectFirst[Take[arms["shared"],n],crossQ[c,#]&,None];
initialWord[arms_,i_] := digits[SelectFirst[Table[arms[m][[i]]["word"],
  {m,{"shared","same","none","fixed","producer"}}],ListQ,{}]];

(* Recompute a size-matched diagnostic. The number of available words is
   known before a proposal. The diagnostic never reads their contents. *)
shortWords = Join @@ Table[Tuples[{False,True},k],{k,0,6}];
shortest[c_,shared_] := Module[{size = 0,tests = 0,hits = {},first},
  Do[first = SelectFirst[Range[size],failsQ[c[[i]],shortWords[[#]]]&,None];
     If[first === None,tests += size,tests += first;AppendTo[hits,i]];
     If[shared[[i]]["status"] === "refuted",size++],{i,Length[shared]}];
  <|"hits" -> hits,"tests" -> tests|>];
filtered[a_] := Lookup[Select[a,#["status"] === "screened"&],"seq",{}];
bothChanged[c_,r_] := sourceQ[r] &&
  AllTrue[{"left","right"},c[[r["seq"]]][#] =!= c[[r["source"]]][#] &];
ruleChanged[c_,r_] := sourceQ[r] &&
  AnyTrue[{"left","right"},Rest[c[[r["seq"]]][#]] =!= Rest[c[[r["source"]]][#]] &];
links[ids_,go_] := If[ids === {},hint["None"],Grid[Partition[jump[#,go]& /@ ids,UpTo[11]]]];
transferTable[c_,shared_,go_] := With[{cross = Select[shared,crossQ[c,#]&]},
  table[{"Compared with the source","Empty ε","Nonempty word"},
    Function[set,Prepend[Table[
      links[Lookup[Select[Last[set],(#["word"] === {}) === empty &],"seq",{}],go],
      {empty,{True,False}}],First[set]]] /@ {
        {"Both expressions changed",Select[cross,bothChanged[c,#]&]},
        {"An update rule changed",Select[cross,ruleChanged[c,#]&]},
        {"Same rules, different start",Select[cross,!ruleChanged[c,#]&]}}]];
filters[c_,arms_,n_,go_] := Module[{shared = Take[arms["shared"],n],hits,ordered,rows},
  hits = filtered[shared]; ordered = shortest[c,shared];
  rows = {{"Same expressions",filtered[Take[arms["same"],n]]},
          {"Short words",filtered[Take[arms["fixed"],n]]},
          {"Shortest first",ordered["hits"]}};
  Column[{
    title["Which claims did shared words catch?"],
    line["Compare the shared filter with each alternative, proposal by proposal. Choose a number to inspect a claim where the two filters disagree."],
    table[{"Alternative","Shared only","Both","Alternative only","Neither"},
      Function[p,With[{alt = Last[p]},{First[p],Length[Complement[hits,alt]],Length[Intersection[hits,alt]],
          Length[Complement[alt,hits]],n-Length[Union[alt]]}]] /@ rows],
    Column[Function[p,With[{alt = Last[p]},OpenerView[{Style[First[p],Bold,navy],
      Grid[{{hint["Shared only"],links[Complement[hits,alt],go]},
        {hint["Alternative only"],links[Complement[alt,hits],go]}},Alignment -> Left]}]]] /@ rows],
    title["What changed when a word worked on a different pair?"],
    transferTable[c,shared,go],
    line[hint["The first row can overlap the other two. An empty word tests only the starting values. It never applies an update rule."]],
    line[hint[Row[{"Shortest first is a separate calculation. At each step it tries as many words as the shared filter has stored, ordered by length and then by bit pattern. It took ",
      ordered["tests"]," word checks, versus ",Total[Lookup[shared,"tests"]]," for shared words. No Lean calls or times are attributed to this calculation."}]]]
  },Spacings -> 1]];

tabs = {"Overview","Filters","Word ledger","Claim"};
panel[$Failed,path_] := Style[Column[{"Unable to read the counterexample experiment.",path,
  "Choose a local report up to 32 MiB with valid totals and earlier witness links."}],rust];
panel[d_,path_] := With[{c = d["claims"],all = AssociationMap[
    Function[m,SelectFirst[d["arms"],#["method"] === m&]["rows"]],Keys[names]]},
  DynamicModule[{history = c,arms = all,n = Length[c],total = Length[c],tab = "Overview",method = "shared",
     selected = 1,word = initialWord[all,1]},
    Column[{
      Row[{hint["Proposals through   "],Button["First",n = 1;selected = 1;word = initialWord[arms,1]],
        If[Length[c] > 1,Slider[Dynamic[n,Function[k,n = k;
           If[selected > k,selected = k;word = initialWord[arms,k]]]],{1,Length[c],1},ImageSize -> 280],Spacer[6]],
        Button["Full run",n = total],Spacer[15],Dynamic[title[Row[{n," / ",total}]]]}],
      Row[{SetterBar[Dynamic[tab],tabs],Spacer[24],
        Dynamic[With[{t = firstTransfer[history,arms,n]},
          If[t === None,hint["No transfer across pairs yet."],
            With[{j = t["seq"]},Button["First transfer across pairs",
              selected = j; word = initialWord[arms,j]; tab = "Claim"]]]],TrackedSymbols :> {n}]}],
      Dynamic[Module[{i = Min[n,selected],go,follow,copy},
        go = Function[j,selected = j; word = initialWord[arms,j]; tab = "Claim"];
        follow = Function[{j,w},selected = j; word = digits[w]; tab = "Claim"];
        copy = Function[w,word = digits[w]];
        Switch[tab,
          "Overview",overview[history,arms,n],
          "Filters",filters[history,arms,n,go],
          "Word ledger",Column[{
            SetterBar[Dynamic[method],{"shared" -> "Shared words","same" -> "Same expressions"}],
            ledger[history,arms[method],n,follow]},Spacings -> 1],
          "Claim",With[{idx = i,choose = go},
            Column[{
              Row[{hint["Proposal   "],PopupMenu[Dynamic[Min[n,selected],choose],Range[n]],Spacer[12],
                Button["Previous",choose[Max[1,idx-1]]],Button["Next",choose[Min[n,idx+1]]]}],
              claim[history,arms,idx,follow,copy],
              Row[{hint["Try a word   "],InputField[Dynamic[word],String,FieldSize -> 24,ContinuousAction -> True],
                Button["Empty ε",word = ""],Button["0",word = "0"],Button["1",word = "1"],
                Button["Default word",word = initialWord[arms,idx]]}],
              Dynamic[traceView[history[[idx]],word],TrackedSymbols :> {word}]
            },Spacings -> .8]]
        ]],TrackedSymbols :> {tab,n,selected,method}],
      Tooltip[hint["Offline report     " <> FileNameTake[path] <> "     •     This viewer does not replay Lean."],path]
    },Spacings -> 1]]];
D2CounterexamplesView[path_String:snapshot] := panel[D2CounterexamplesData[path],path];
End[];
EndPackage[];
