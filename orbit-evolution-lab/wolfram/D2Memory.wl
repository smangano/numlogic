(* D2.3 read-only memory viewer. No imported expression is evaluated.
   Display checks cover shape and links. Only the driver can replay a proof. *)
BeginPackage["OrbitEvolutionLab`D2Memory`"];
D2MemoryView::usage = "D2MemoryView[] explores the bundled memory and comparison. D2MemoryView[path] opens a local JSON export. D2MemoryView[path, comparisonPath] adds a paired search report.";
D2MemoryHistory::usage = "D2MemoryHistory[n] returns the first n records. D2MemoryHistory[n,path] uses a local export.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","memory.json"}]];
comparisonPath = FileNameJoin[{DirectoryName[snapshot],"comparison.json"}];
hashQ[x_] := StringQ[x] && StringMatchQ[x, RegularExpression["[0-9a-f]{64}"]];
helperQ[h_] := AssociationQ[h] && StringQ[h["name"]] && hashQ[h["id"]] && BooleanQ[h["used"]] &&
  AssociationQ[h["definition"]] && h["definition"]["name"] === h["name"] &&
  MatchQ[h["definition"]["params"],{{_String,_}...}] && ListQ[h["definition"]["body"]] &&
  KeyExistsQ[h,"result"] && ListQ[h["dependencies"]] &&
  AllTrue[h["dependencies"],hashQ];
witnessQ[w_] := w === Null || AssociationQ[w] && (
  MatchQ[w["word"],{(True | False)...}] ||
  IntegerQ[w["seed"]] && MatchQ[w["orbit"],{__Integer}] && First[w["orbit"]] === w["seed"]);
relation[op_,x_,y_] := Switch[op,"eq",x === y,"le",x <= y,"lt",x < y];
responseQ[e_,a_,i_] := Module[{r = e["response"],j,source},
  If[!KeyExistsQ[e,"response"],Return[True]];
  If[!AssociationQ[r] || !IntegerQ[r["seq"]] || !(1 <= r["seq"] < i),Return[False]];
  j = r["seq"]; source = a[[j]];
  e["goal"] === "word" && e["kind"] === "attempt" && BooleanQ[r["passed"]] &&
    AllTrue[{source,e},#["kind"] === "attempt" && #["goal"] === "word" &&
      MatchQ[#["program"]["body"],{"eq"|"le"|"lt",_,_}] &] &&
    r["from"] === First[source["program"]["body"]] && r["to"] === First[e["program"]["body"]] &&
    r["from"] =!= r["to"] && source["program"]["defs"] === e["program"]["defs"] &&
    Rest[source["program"]["body"]] === Rest[e["program"]["body"]] &&
    Switch[r["kind"],
      "word",source["status"] === "refuted" && r["word"] === source["witness"]["word"] &&
        MatchQ[r["word"],{(True|False)...}] && IntegerQ[r["left"]] && IntegerQ[r["right"]] &&
        !relation[r["from"],r["left"],r["right"]] &&
        relation[r["to"],r["left"],r["right"]] === r["passed"],
      "closure",source["status"] === "open" && source["failed"] === "closure",_,False]
  ];
weakeningQ[e_,source_] := With[{law = source["program"],out = e["program"]},
  source["kind"] === "attempt" && source["goal"] === "word" &&
  source["packet"]["kind"] === "induction" && source["claim"]["law"] === law &&
  MatchQ[law["body"],{"lt"|"eq",{"fold",{"input"},{"int",_Integer},_String},
    {"fold",{"input"},{"int",_Integer},_String}}] &&
  e["claim"]["law"] === out && out === ReplacePart[law,{Key["body"],1} -> "le"]];
eventQ[e_, i_, all_] := With[{before = Function[j,IntegerQ[j] && 1 <= j < i], t = e["target"]},
  e["seq"] === i && hashQ[e["id"]] && hashQ[e["artifact"]] &&
  e["previous"] === If[i === 1,StringRepeat["0",64],all[[i-1]]["id"]] &&
  AllTrue[Lookup[e,{"title","origin","time","status","reason","partner","goal","language"}],StringQ] &&
  IntegerQ[e["elapsed_ms"]] && e["language"] === "D2.1" && KeyExistsQ[e,"packet"] &&
  If[MemberQ[{"proved","refuted"},e["status"]],StringQ[e["source"]] && StringQ[e["checker"]],
    e["source"] === Null && e["checker"] === Null] &&
  Switch[e["kind"], "program",e["status"] === "saved", "attempt",
    MemberQ[{"proved","refuted","open","rejected","error"},e["status"]],
    "composition",MemberQ[{"proved","rejected","error"},e["status"]] &&
      MatchQ[e["requested"],{_Integer,_Integer}] && AllTrue[e["requested"],before],
    "weakening",e["goal"] === "word" && e["packet"] === Null &&
      MemberQ[{"proved","rejected","error"},e["status"]] &&
      MatchQ[e["requested"],{_Integer}] && before[First[e["requested"]]],
    "import",MemberQ[{"rejected","error"},e["status"]] &&
      MatchQ[e["requested"],{_Integer}] && before[First[e["requested"]]],
    "protect",e["status"] === "protected","release",e["status"] === "released",
    "note",e["status"] === "recorded",_,False] &&
  MatchQ[e["failed"],Null | _String] && witnessQ[e["witness"]] && responseQ[e,all,i] &&
  ((e["status"] === "refuted") === (e["witness"] =!= Null)) &&
  MatchQ[e["program"],Null | _Association] && MatchQ[e["claim"],Null | _Association] &&
  ListQ[e["helpers"]] && AllTrue[e["helpers"],helperQ] &&
  AllTrue[Lookup[e,{"parents","uses","premises"}], ListQ[#] && AllTrue[#,before] &] &&
  AllTrue[e["uses"], Function[j,
    AnyTrue[all[[j]]["helpers"],#["name"] === e["name"] && #["id"] === e["helper_id"] &] &&
    AnyTrue[e["helpers"],#["name"] === e["alias"] && #["id"] === e["helper_id"] && #["used"] &]]] &&
  If[MemberQ[{"composition","weakening"},e["kind"]] && e["status"] === "proved",
    e["requested"] === e["premises"] && AllTrue[e["premises"], all[[#]]["status"] === "proved" &] &&
      (e["kind"] === "composition" || weakeningQ[e,all[[First[e["premises"]]]]]),
    e["premises"] === {}] &&
  If[MemberQ[{"protect","release"},e["kind"]],
    before[t] && all[[t]]["kind"] === "program" && hashQ[e["helper_id"]] && StringQ[e["name"]] &&
      AnyTrue[all[[t]]["helpers"],#["name"] === e["name"] && #["id"] === e["helper_id"] &], t === Null]];
(* The receipt is external evidence. Reject a stale or partial attachment, even when
   its sequence numbers happen to refer to plausible events in this history. *)
receiptQ[d_] := !KeyExistsQ[d,"replay"] || With[{r = d["replay"],
    checked = Select[d["events"],MemberQ[{"proved","refuted"},#["status"]] &]},
  AssociationQ[r] && r["format"] === "oel.d2.replay.v1" && r["head"] === d["head"] &&
    StringQ[r["time"]] && StringMatchQ[r["time"],RegularExpression["[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z"]] &&
    hashQ[r["basis"]] && StringQ[r["checker"]] &&
    AllTrue[checked,#["basis"] === r["basis"] && #["checker"] === r["checker"] &] &&
    MatchQ[r["events"],{___Association}] &&
    (Lookup[#,{"seq","id","status"}]& /@ r["events"]) === (Lookup[#,{"seq","id","status"}]& /@ checked)];
validQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.memory.v1" &&
  MatchQ[d["events"],{___Association}] && With[{a = d["events"]},
    If[a === {}, d["head"] === StringRepeat["0",64],
      DuplicateFreeQ[Lookup[a,"id"]] && d["head"] === Last[a]["id"] &&
      AllTrue[Range[Length[a]],eventQ[a[[#]],#,a] &]]] && receiptQ[d];
readJSON[path_String] := Quiet[Check[
  If[FileType[path] =!= File || FileByteCount[path] > 32*2^20, $Failed,
    Import[path,"RawJSON"]],$Failed]];
readData[path_String] := With[{d = readJSON[path]},If[TrueQ[validQ[d]],d,$Failed]];
D2MemoryHistory[n_Integer, path_String:snapshot] := With[{d = readData[path]},
  If[AssociationQ[d] && 0 <= n <= Length[d["events"]], Take[d["events"],n], $Failed]];

(* Pair by seed and require the same cap, source helper and archive. The driver
   checks the proof results. Here we recompute counts from first-hit positions. *)
armQ[r_,max_,retained_,checked_] := AssociationQ[r] &&
  If[r["first"] === Null,r["via"] === "none" && r["candidate"] === Null,
    IntegerQ[r["first"]] && 1 <= r["first"] <= max && MemberQ[checked,r["candidate"]] &&
      If[retained && r["first"] === 1,r["via"] === "retained",r["via"] === "fresh"]];
pairQ[p_,budget_,checked_] := With[{s = p["with_memory"],b = p["without_memory"]},
  armQ[s,budget,True,checked] && armQ[b,budget,False,checked] &&
    (* A miss on the first retained proposal shifts the same fresh stream by one. *)
    (s["via"] === "retained" || If[b["first"] === Null || b["first"] === budget,
      s["first"] === Null,s["first"] === b["first"]+1 && s["candidate"] === b["candidate"]])];
caseQ[c_,a_,r_] := AssociationQ[c] && IntegerQ[c["seq"]] && 1 <= c["seq"] <= Length[a] &&
  AnyTrue[a[[c["seq"]]]["helpers"], #["name"] === c["name"] && #["id"] === c["id"] &] &&
  MatchQ[c["pairs"],{__Association}] && Lookup[c["pairs"],"seed"] === r["seeds"] &&
  AllTrue[c["pairs"],pairQ[#,r["budget"],r["checked"]] &];
comparisonQ[r_,d_] := AssociationQ[r] && r["format"] === "oel.d2.pairs.v1" &&
  r["head"] === d["head"] && IntegerQ[r["budget"]] && IntegerQ[r["fresh_count"]] &&
  1 <= r["budget"] <= r["fresh_count"] + 1 && ListQ[r["checked"]] && AllTrue[r["checked"],hashQ] &&
  AssociationQ[r["target"]] && IntegerQ[r["target"]["start"]] &&
  MatchQ[r["target"]["rows"],{{_Integer,0|1}..}] &&
  MatchQ[r["seeds"],{__Integer}] && DuplicateFreeQ[r["seeds"]] &&
  MatchQ[r["cases"],{__Association}] && AllTrue[r["cases"],caseQ[#,d["events"],r] &] &&
  DuplicateFreeQ[Lookup[r["cases"],"id"]] &&
  SameQ @@ (Lookup[#["pairs"],"without_memory"]& /@ r["cases"]) &&
  ListQ[Lookup[r,"direct",{}]] && AllTrue[Lookup[r,"direct",{}], IntegerQ[#] && 1 <= # <= Length[d["events"]] &&
    d["events"][[#]]["status"] === "proved" && d["events"][[#]]["goal"] === "word" &];
hitQ[r_,n_] := IntegerQ[r["first"]] && r["first"] <= n;
outcome[p_,n_] := Switch[{hitQ[p["with_memory"],n],hitQ[p["without_memory"],n]},
  {True,False},1, {True,True},2, {False,True},3, {False,False},4];
outcomes[c_,n_] := BinCounts[outcome[#,n]& /@ c["pairs"],{1,5,1}];

(* Every panel, including later uses and current protection, receives only the prefix.
   Filtering changes the selection list, never the evidence for a selected record. *)
protected[a_] := Keys[Select[Association[Cases[a, r_ /; IntegerQ[r["target"]] :> (r["helper_id"] -> r["kind"])]],
  # === "protect" &]];
hasProtected[e_,pins_] := e["kind"] === "program" && AnyTrue[e["helpers"], MemberQ[pins,#["id"]] &];
later[a_, i_, key_] := Cases[Drop[a,i], r_ /; MemberQ[r[key],i] :> r["seq"]];
matches[e_, scope_, q_, pins_] :=
  Switch[scope, "All",True, "Protected",hasProtected[e,pins], "Failed obligation",StringQ[e["failed"]],
    "Response",KeyExistsQ[e,"response"],
    _,e["status"] === scope] &&
  (q === "" || AnyTrue[Join[Lookup[e,{"title","id","origin","reason","goal","kind","partner"}],
     ToString /@ {e["seq"],e["failed"]}, #["name"] & /@ e["helpers"]],
    StringContainsQ[#,q,IgnoreCase -> True] &]);

navy = RGBColor["#19364B"]; teal = RGBColor["#006F6D"]; rust = RGBColor["#AA471C"];
indigo = RGBColor["#52508F"]; muted = RGBColor["#506675"]; sky = RGBColor["#EEF4F7"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily -> "Menlo",navy,12];
line[s_] := Pane[s,ImageSize -> 725];
badge[s_] := Style[ToUpperCase[s], Bold, 11, Switch[s,"proved"|"protected",teal,
  "refuted"|"rejected"|"error",rust,"open",indigo,_,muted]];
verdict[e_,receipt_] := If[MemberQ[{"proved","refuted"},e["status"]],
  Row[{hint["Recorded as   "],badge[e["status"]],Spacer[16],
    If[AssociationQ[receipt],Style["Lean replay reported   " <> receipt["time"],teal,12],
      hint["No replay receipt shown"]]}],badge[e["status"]]];
textPane[s_] := Pane[mono[s],ImageSize -> {710,UpTo[230]},Scrollbars -> Automatic];
jsonPane[x_] := textPane[ExportString[x,"RawJSON","Compact" -> False]];
wordText[{}] = "∅";
wordText[bits_] := StringJoin[bits /. {True -> "1",False -> "0"}];
witnessView[Null] := Nothing;
witnessView[w_] := Column[{title["Counterexample"],
  If[KeyExistsQ[w,"word"],line[Row[{hint["Word in input order    "],mono[wordText[w["word"]]]}]],
    line[Row[{hint["Seed  "],w["seed"],Spacer[24],hint["Orbit  "],mono[Row[w["orbit"]," → "]]}]]]}];
opText[op_] := Switch[op,"eq","=","le","≤","lt","<"];
responseView[r_] := Framed[Column[{
  Row[{title["Response to #" <> ToString[r["seq"]]],Spacer[20],
    Style[If[r["passed"],"Passed this check","Failed this check"],Bold,If[r["passed"],teal,rust]]}],
  If[r["kind"] === "word",
    Row[{hint["Earlier word   "],mono[wordText[r["word"]]],Spacer[25],
      Row[{r["left"],opText[r["from"]],r["right"]}," "],hint["   changed to   "],
      Row[{r["left"],opText[r["to"]],r["right"]}," "]}],
    Row[{hint["Induction check   "],opText[r["from"]],hint["   changed to   "],opText[r["to"]]}]],
  line[hint["This tests one earlier obstacle. The proof status above concerns the entire claim."]]
  },Spacings -> .5],Background -> sky,FrameStyle -> None,FrameMargins -> 10];
evidence[e_] := Column[{
  If[e["program"] === Null,Nothing,line[mono[term[e["program"]["body"]]]]],
  If[KeyExistsQ[e,"response"],responseView[e["response"]],Nothing],
  If[e["reason"] === "",Nothing,line[e["reason"]]],
  If[e["uses"] === {},Nothing,line[Row[{hint["Imported   "],mono[e["name"]],hint["   as   "],mono[e["alias"]]}]]],
  If[e["target"] === Null,Nothing,Column[{title[Row[{"Helper   ",e["name"],"   from #",e["target"]}]],mono[e["helper_id"]]}]],
  If[e["failed"] === Null, Nothing, Style[Row[{"Failed obligation    ",e["failed"]}],Bold,rust]],
  witnessView[e["witness"]],
  If[KeyExistsQ[e,"potential"],line[Row[{hint["Inferred state prices   "],mono[e["potential"]]}]],Nothing],
  If[e["partner"] === "",Nothing,line[Row[{hint["Suggested partner    "],e["partner"]}]]],
  If[MemberQ[{"composition","weakening"},e["kind"]] && e["premises"] === {},
    line[Row[{hint["Requested records   "],e["requested"]}]],Nothing],
  If[e["claim"] === Null,Nothing,OpenerView[{"Submitted claim",jsonPane[e["claim"]]}]],
  If[e["packet"] === Null,Nothing,OpenerView[{"Evidence packet",jsonPane[e["packet"]]}]],
  If[e["source"] === Null,Nothing,OpenerView[{"Lean source",textPane[e["source"]]}]],
  If[e["status"] === "open",hint["This attempt left the claim undecided."],Nothing]
  },Spacings -> .75];

(* Render D2 terms as text. Function names, parameters and operators stay strings. *)
term[{"var",x_String}] := x;
term[{"int",x_Integer}] := ToString[x];
term[{"bool",x_?BooleanQ}] := ToString[x];
term[{"word",bits:{(True | False)...}}] := wordText[bits];
term[{"call",name_String,args___}] := name <> "(" <> StringRiffle[term /@ {args},", "] <> ")";
term[{op_String,args___}] := op <> "(" <> StringRiffle[term /@ {args},", "] <> ")";
term[x_] := ToString[x];
definition[h_,pins_] := Column[{
  Row[{Style[h["name"],Bold,navy],hint["    →    "],mono[term[h["result"]]],Spacer[24],
    If[TrueQ[h["used"]],Style["Reachable from entry",teal],hint["Declared only"]],
    If[MemberQ[pins,h["id"]],Style["     Protected",Bold,indigo],Nothing]}],
  line[mono[h["name"] <> "(" <> StringRiffle[(First[#] <> " : " <> term[Last[#]]) & /@
    h["definition"]["params"],", "] <> ") = " <> term[h["definition"]["body"]]]],
  line[hint[h["id"]]],
  If[h["dependencies"] === {},Nothing,Column[Join[{hint["Depends on"]},mono /@ h["dependencies"]]]],
  OpenerView[{"Definition",jsonPane[h["definition"]]}]},Spacings -> .45];
definitions[e_,pins_] := If[e["program"] === Null,hint["No program on this record."],
  Column[Join[{title["Entry expression"],line[mono[term[e["program"]["body"]]]]},
    (definition[#,pins] & /@ e["helpers"]), {OpenerView[{"Full program",jsonPane[e["program"]]}]}],Spacings -> 1]];

short[s_] := If[StringLength[s] <= 54, s, StringTake[s,53] <> "…"];
label[e_] := "#" <> ToString[e["seq"]] <> "   " <> short[e["title"]];
links[a_,ids_,go_] := If[ids === {},hint["None"],
  Pane[Column[Function[i,Button[Tooltip[label[a[[i]]],a[[i]]["title"]],go[i],
    Appearance -> "Frameless",BaseStyle -> {teal,Bold}]] /@ ids],ImageSize -> {520,UpTo[114]},Scrollbars -> Automatic]];
connections[a_,e_,go_] := With[{i = e["seq"]},
  Column[{
    hint["Choose a linked record to inspect it at this point in the history."],
    Grid[{
      {hint["Declared parents"],links[a,e["parents"],go]},
      {hint["Imported helpers from"],links[a,e["uses"],go]},
      {hint["Responds to"],links[a,If[KeyExistsQ[e,"response"],{e["response"]["seq"]},{}],go]},
      {hint["Later responses"],links[a,Cases[Drop[a,i],r_ /; KeyExistsQ[r,"response"] &&
        r["response"]["seq"] === i :> r["seq"]],go]},
      {hint["Unsuccessful requests"],links[a,If[MemberQ[{"import","composition","weakening"},e["kind"]] &&
        e["status"] =!= "proved", e["requested"], {}],go]},
      {hint["Proof premises"],links[a,e["premises"],go]},
      {hint["Later helper imports"],links[a,later[a,i,"uses"],go]},
      {hint["Later proofs citing this"],links[a,later[a,i,"premises"],go]},
      {hint["Later descendants (direct)"],links[a,later[a,i,"parents"],go]},
      {hint["Reviewed program"],links[a,DeleteCases[{e["target"]},Null],go]},
      {hint["Reviews of these helpers"],links[a,Cases[a,r_ /; IntegerQ[r["target"]] &&
        AnyTrue[e["helpers"],#["id"] === r["helper_id"] &] :> r["seq"]],go]}
    },Alignment -> {Left,Top},Spacings -> {1.7,.65}],
    line[hint["Parents record inspiration. Imports identify code reuse. Proof premises support a derivation."]]
    },Spacings -> .7]];
provenance[e_,receipt_] := Column[{
  Row[{hint["Language   "],e["language"],Spacer[25],hint["Elapsed   "],e["elapsed_ms"]," ms"}],
  If[e["checker"] === Null, Nothing, Row[{hint["Checker   "],mono[e["checker"]]}]],
  If[e["checker"] === Null || !AssociationQ[receipt],Nothing,
    Column[{line[hint["The receipt reports a replay of this export. This notebook reads it offline. Run the driver to verify it independently."]],
      OpenerView[{"Replay receipt",jsonPane[receipt]}]}]],
  hint["Record ID"],mono[e["id"]],hint["Artifact ID"],mono[e["artifact"]],
  OpenerView[{"Full exported record",jsonPane[e]}]},Spacings -> .7];

details[a_,e_,tab_,go_,pins_,receipt_] := Column[{
  line[title["#" <> ToString[e["seq"]] <> "    " <> e["title"]]],
  Row[{verdict[e,receipt],Spacer[16],hint[e["kind"] <> "   /   " <> e["goal"]],Spacer[20],
    If[hasProtected[e,pins],Style["Contains a protected helper",teal,Bold],Nothing]}],
  line[hint[Row[{e["origin"],Spacer[26],e["time"]}]]],
  Switch[tab,"Evidence",evidence[e],"Definitions",definitions[e,pins],
    "Connections",connections[a,e,go],"Provenance",provenance[e,receipt]]
  },Spacings -> .9];
counts[a_,pins_] := With[{t = Counts[Lookup[a,"status"]]},
  Framed[Row[{Row[{title[Length[a]]," records"}],Row[{hint["Recorded proofs   "],Lookup[t,"proved",0]}],
    Row[{hint["Recorded refutations   "],Lookup[t,"refuted",0]}],Row[{badge["open"],"   ",Lookup[t,"open",0]}],
    Row[{hint["Protected helpers"],"   ",Length[pins]}]},Spacer[18]],
    FrameStyle -> None,Background -> sky,FrameMargins -> {{14,14},{8,8}}]];
pairColors = {teal,indigo,rust,RGBColor["#DCE4EA"]};
pairLabels = {"With only","Both","Without only","Neither"};
bar[values_] := With[{edges = Prepend[Accumulate[values],0]/Total[values]},
  Graphics[Table[{pairColors[[j]],Rectangle[{edges[[j]],0},{edges[[j+1]],1}]},{j,4}],
    AspectRatio -> 1/12, PlotRangePadding -> 0,ImageSize -> 180]];
hitText[r_,n_] := If[hitQ[r,n],Row[{r["first"],"   ",hint[r["via"]]}],hint["—"]];
helperName[c_] := Row[{"#",c["seq"],"   ",mono[c["name"]]}];
caseRow[c_,n_] := With[{v = outcomes[c,n]},
  Join[{helperName[c],v[[1]]+v[[2]],v[[2]]+v[[3]],bar[v]},v]];
attempts[c_,n_] := OpenerView[{Row[{helperName[c],hint["     First successful attempt per seed"]}],
  Pane[Grid[Prepend[Table[{p["seed"],hitText[p["with_memory"],n],hitText[p["without_memory"],n],
    pairLabels[[outcome[p,n]]]},{p,c["pairs"]}],hint /@ {"Seed","With memory","Without memory","Outcome"}],
    Alignment -> Left,Spacings -> {3,.5}],ImageSize -> {710,UpTo[190]},Scrollbars -> Automatic]}];
comparisonView[Null,_] := hint["Load a paired report with D2MemoryView[historyPath, comparisonPath]."];
comparisonView[$Failed,_] := Style["The comparison is missing, malformed or from a different history.",rust];
comparisonView[r_Association,n_] := Column[{
  title["Did a retained helper change which runs reached the proof?"],
  line["Both runs get the same limit to prove the scanner reaches zero within its initial bit width. With memory, the retained helper takes the first attempt. Both can find a solution among the same shuffled fresh candidates."],
  line[hint["These are reported control results. No evolution is involved. The bundled target is the known countdown."]],
  Row[{title[n],If[n === 1," attempt per run"," attempts per run"],Spacer[25],Length[r["seeds"]]," paired seeds per helper"}],
  Grid[Prepend[caseRow[#,n]& /@ r["cases"],Join[hint /@ {"Helper","With","Without","Paired outcomes"},
    MapThread[Style[#1,Bold,12,#2] &,{pairLabels,ReplacePart[pairColors,4 -> muted]}]]],
    Alignment -> {Center,Center},Spacings -> {1.1,1},Background -> {None,{sky,None}}],
  line[hint["With only and Without only count seeds where just one run succeeded. A dash means no success by this cutoff."]],
  Column[attempts[#,n]& /@ r["cases"]],
  If[Lookup[r,"direct",{}] === {},Nothing,
    line[Row[{hint["Direct induction succeeded after inlining helpers and dropping earlier premises    "],
      StringRiffle[("#"<>ToString[#]) & /@ r["direct"],", "]}]]],
  OpenerView[{"Target scanner",jsonPane[r["target"]]}]
  },Spacings -> 1];
tabs = {"Evidence","Definitions","Connections","Provenance","Comparison"};
scopes = {"All" -> "All records","Protected" -> "Active protection","Failed obligation" -> "Failed obligation",
  "Response" -> "Responses",
  "saved" -> "Saved","proved" -> "Recorded proofs","open" -> "Open","refuted" -> "Recorded refutations","rejected" -> "Rejected",
  "error" -> "Error","recorded" -> "Notes","protected" -> "Nominations","released" -> "Released"};
panel[$Failed,path_,_] := Style[Column[{"Unable to load D2.3 memory.",path,
  "Choose a local export up to 32 MiB with valid links and a matching replay receipt if one is attached."}],rust];
panel[d_Association,path_,report_] := If[d["events"] === {},hint["The memory has no records yet."],
  DynamicModule[{history = d["events"],total = Length[d["events"]],n = Length[d["events"]],
    receipt = Lookup[d,"replay",Null],pairs = report,cap = If[AssociationQ[report],Min[8,report["budget"]],1],
    selected = 1,q = "",scope = "All",tab = "Evidence"},
  Column[{
    Row[{hint["History through   "],Button["Previous",n = Max[1,n-1]],
      If[total > 1,Slider[Dynamic[n],{1,total,1},ImageSize -> 250],Spacer[8]],
      Button["Next",n = Min[total,n+1]],Button["Latest",n = total],Spacer[18],
      Dynamic[title[Row[{n," / ",total}]]]}],
    Dynamic[With[{a = Take[history,n]},counts[a,protected[a]]],TrackedSymbols :> {n}],
    SetterBar[Dynamic[tab],tabs],
    Dynamic[If[tab === "Comparison",
      If[n === total && AssociationQ[pairs] && pairs["budget"] > 1,
        Row[{hint["Attempt limit   "],Button["First",cap = 1],Slider[Dynamic[cap],{1,pairs["budget"],1},ImageSize -> 265],
          Button["Full budget",cap = pairs["budget"]]}],Spacer[0]],
      Row[{hint["Filter   "],PopupMenu[Dynamic[scope],scopes],Spacer[14],
        hint["Search   "],InputField[Dynamic[q],String,FieldSize -> 22,ContinuousAction -> True],
        Button["Clear",q = "";scope = "All"]}]],TrackedSymbols :> {tab,n}],
    Dynamic[Module[{a = Take[history,n],pins,rows,ids,i},
      If[tab === "Comparison",Return[If[n === total,comparisonView[pairs,cap],
        hint["Choose Latest to see a comparison attached to the full history."]]]];
      pins = protected[a];
      rows = Select[a,matches[#,scope,StringTrim[q],pins] &];
      If[rows === {},hint["No matching records yet. Clear the filters or move the slider forward."],
        ids = Lookup[rows,"seq"]; i = If[MemberQ[ids,selected],selected,Last[ids]];
        Column[{
          Row[{With[{choices = ids},PopupMenu[Dynamic[If[MemberQ[choices,selected],selected,Last[choices]],(selected = #) &],
            MapThread[Rule,{choices,label /@ rows}]]],Spacer[15],hint[Row[{Length[rows]," matches"}]]}],
          details[a,a[[i]],tab,Function[j,selected = j; scope = "All"; q = ""],pins,
            If[n === total,receipt,Null]]
        },Spacings -> 1]]],TrackedSymbols :> {n,selected,q,scope,tab,cap}],
    Tooltip[hint["Read-only export     " <> FileNameTake[path]],path]
    },Spacings -> 1]]];
D2MemoryView[] := D2MemoryView[snapshot,comparisonPath];
D2MemoryView[path_String] := panel[readData[path],path,Null];
D2MemoryView[path_String,reportPath_String] := With[{d = readData[path],r = readJSON[reportPath]},
  panel[d,path,If[AssociationQ[d] && TrueQ[comparisonQ[r,d]],r,$Failed]]];
End[];
EndPackage[];
