(* D2.3 read-only memory viewer. No imported expression is evaluated.
   The exporter checks the archive. Here we check display fields and link integrity. *)
BeginPackage["OrbitEvolutionLab`D2Memory`"];
D2MemoryView::usage = "D2MemoryView[] explores the bundled memory. D2MemoryView[path] opens a local JSON export.";
D2MemoryHistory::usage = "D2MemoryHistory[n] returns the first n records. D2MemoryHistory[n,path] uses a local export.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","memory.json"}]];
hashQ[x_] := StringQ[x] && StringMatchQ[x, RegularExpression["[0-9a-f]{64}"]];
helperQ[h_] := AssociationQ[h] && StringQ[h["name"]] && hashQ[h["id"]] && BooleanQ[h["used"]] &&
  AssociationQ[h["definition"]] && h["definition"]["name"] === h["name"] &&
  MatchQ[h["definition"]["params"],{{_String,_}...}] && ListQ[h["definition"]["body"]] &&
  KeyExistsQ[h,"result"] && ListQ[h["dependencies"]] &&
  AllTrue[h["dependencies"],hashQ];
witnessQ[w_] := w === Null || AssociationQ[w] && (
  MatchQ[w["word"],{(True | False)...}] ||
  IntegerQ[w["seed"]] && MatchQ[w["orbit"],{__Integer}] && First[w["orbit"]] === w["seed"]);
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
    "import",MemberQ[{"rejected","error"},e["status"]] &&
      MatchQ[e["requested"],{_Integer}] && before[First[e["requested"]]],
    "protect",e["status"] === "protected","release",e["status"] === "released",
    "note",e["status"] === "recorded",_,False] &&
  MatchQ[e["failed"],Null | _String] && witnessQ[e["witness"]] &&
  ((e["status"] === "refuted") === (e["witness"] =!= Null)) &&
  MatchQ[e["program"],Null | _Association] && MatchQ[e["claim"],Null | _Association] &&
  ListQ[e["helpers"]] && AllTrue[e["helpers"],helperQ] &&
  AllTrue[Lookup[e,{"parents","uses","premises"}], ListQ[#] && AllTrue[#,before] &] &&
  AllTrue[e["uses"], Function[j,
    AnyTrue[all[[j]]["helpers"],#["name"] === e["name"] && #["id"] === e["helper_id"] &] &&
    AnyTrue[e["helpers"],#["name"] === e["alias"] && #["id"] === e["helper_id"] && #["used"] &]]] &&
  If[e["kind"] === "composition" && e["status"] === "proved",
    Length[e["premises"]] === 2 && e["requested"] === e["premises"] &&
      AllTrue[e["premises"], all[[#]]["status"] === "proved" &],
    e["premises"] === {}] &&
  If[MemberQ[{"protect","release"},e["kind"]],
    before[t] && all[[t]]["kind"] === "program" && hashQ[e["helper_id"]] && StringQ[e["name"]] &&
      AnyTrue[all[[t]]["helpers"],#["name"] === e["name"] && #["id"] === e["helper_id"] &], t === Null]];
validQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.memory.v1" &&
  MatchQ[d["events"],{___Association}] && With[{a = d["events"]},
    If[a === {}, d["head"] === StringRepeat["0",64],
      DuplicateFreeQ[Lookup[a,"id"]] && d["head"] === Last[a]["id"] &&
      AllTrue[Range[Length[a]],eventQ[a[[#]],#,a] &]]];
readData[path_String] := Quiet[Check[
  If[FileType[path] =!= File || FileByteCount[path] > 32*2^20, $Failed,
    With[{d = Import[path,"RawJSON"]}, If[TrueQ[validQ[d]], d["events"], $Failed]]], $Failed]];
D2MemoryHistory[n_Integer, path_String:snapshot] := With[{a = readData[path]},
  If[ListQ[a] && 0 <= n <= Length[a], Take[a,n], $Failed]];

(* Every panel, including later uses and current protection, receives only the prefix.
   Filtering changes the selection list, never the evidence for a selected record. *)
protected[a_] := Keys[Select[Association[Cases[a, r_ /; IntegerQ[r["target"]] :> (r["helper_id"] -> r["kind"])]],
  # === "protect" &]];
hasProtected[e_,pins_] := e["kind"] === "program" && AnyTrue[e["helpers"], MemberQ[pins,#["id"]] &];
later[a_, i_, key_] := Cases[Drop[a,i], r_ /; MemberQ[r[key],i] :> r["seq"]];
matches[e_, scope_, q_, pins_] :=
  Switch[scope, "All",True, "Protected",hasProtected[e,pins], "Failed obligation",StringQ[e["failed"]],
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
textPane[s_] := Pane[mono[s],ImageSize -> {710,UpTo[230]},Scrollbars -> Automatic];
jsonPane[x_] := textPane[ExportString[x,"RawJSON","Compact" -> False]];
wordText[{}] = "∅";
wordText[bits_] := StringJoin[bits /. {True -> "1",False -> "0"}];
witnessView[Null] := Nothing;
witnessView[w_] := Column[{title["Counterexample"],
  If[KeyExistsQ[w,"word"],line[Row[{hint["Word in input order    "],mono[wordText[w["word"]]]}]],
    line[Row[{hint["Seed  "],w["seed"],Spacer[24],hint["Orbit  "],mono[Row[w["orbit"]," → "]]}]]]}];
evidence[e_] := Column[{
  If[e["program"] === Null,Nothing,line[mono[term[e["program"]["body"]]]]],
  If[e["reason"] === "",Nothing,line[e["reason"]]],
  If[e["uses"] === {},Nothing,line[Row[{hint["Imported   "],mono[e["name"]],hint["   as   "],mono[e["alias"]]}]]],
  If[e["target"] === Null,Nothing,Column[{title[Row[{"Helper   ",e["name"],"   from #",e["target"]}]],mono[e["helper_id"]]}]],
  If[e["failed"] === Null, Nothing, Style[Row[{"Failed obligation    ",e["failed"]}],Bold,rust]],
  witnessView[e["witness"]],
  If[KeyExistsQ[e,"potential"],line[Row[{hint["Inferred state prices   "],mono[e["potential"]]}]],Nothing],
  If[e["partner"] === "",Nothing,line[Row[{hint["Suggested partner    "],e["partner"]}]]],
  If[e["kind"] === "composition" && e["premises"] === {},line[Row[{hint["Requested records   "],e["requested"]}]],Nothing],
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
      {hint["Unsuccessful requests"],links[a,If[MemberQ[{"import","composition"},e["kind"]] &&
        e["status"] =!= "proved", e["requested"], {}],go]},
      {hint["Proved premises"],links[a,e["premises"],go]},
      {hint["Later helper imports"],links[a,later[a,i,"uses"],go]},
      {hint["Later proofs citing this"],links[a,later[a,i,"premises"],go]},
      {hint["Later descendants (direct)"],links[a,later[a,i,"parents"],go]},
      {hint["Reviewed program"],links[a,DeleteCases[{e["target"]},Null],go]},
      {hint["Reviews of these helpers"],links[a,Cases[a,r_ /; IntegerQ[r["target"]] &&
        AnyTrue[e["helpers"],#["id"] === r["helper_id"] &] :> r["seq"]],go]}
    },Alignment -> {Left,Top},Spacings -> {1.7,.65}],
    line[hint["A parent records ancestry. An import records code reuse. Only a proved premise can justify a later proof."]]
    },Spacings -> .7]];
provenance[e_] := Column[{
  Row[{hint["Language   "],e["language"],Spacer[25],hint["Elapsed   "],e["elapsed_ms"]," ms"}],
  If[e["checker"] === Null, Nothing, Row[{hint["Checker   "],mono[e["checker"]]}]],
  hint["Record ID"],mono[e["id"]],hint["Artifact ID"],mono[e["artifact"]],
  OpenerView[{"Full exported record",jsonPane[e]}]},Spacings -> .7];

details[a_,e_,tab_,go_,pins_] := Column[{
  line[title["#" <> ToString[e["seq"]] <> "    " <> e["title"]]],
  Row[{badge[e["status"]],Spacer[16],hint[e["kind"] <> "   /   " <> e["goal"]],Spacer[20],
    If[hasProtected[e,pins],Style["Contains a protected helper",teal,Bold],Nothing]}],
  line[hint[Row[{e["origin"],Spacer[26],e["time"]}]]],
  Switch[tab,"Evidence",evidence[e],"Definitions",definitions[e,pins],
    "Connections",connections[a,e,go],"Provenance",provenance[e]]
  },Spacings -> .9];
counts[a_,pins_] := With[{t = Counts[Lookup[a,"status"]]},
  Framed[Row[{Row[{title[Length[a]]," records"}],Row[{badge["proved"],"   ",Lookup[t,"proved",0]}],
    Row[{badge["refuted"],"   ",Lookup[t,"refuted",0]}],Row[{badge["open"],"   ",Lookup[t,"open",0]}],
    Row[{hint["Protected helpers"],"   ",Length[pins]}]},Spacer[30]],
    FrameStyle -> None,Background -> sky,FrameMargins -> {{14,14},{8,8}}]];
tabs = {"Evidence","Definitions","Connections","Provenance"};
scopes = {"All" -> "All records","Protected" -> "Active protection","Failed obligation" -> "Failed obligation",
  "saved" -> "Saved","proved" -> "Proved","open" -> "Open","refuted" -> "Refuted","rejected" -> "Rejected",
  "error" -> "Error","recorded" -> "Notes","protected" -> "Nominations","released" -> "Released"};
panel[$Failed,path_] := Style[Column[{"Unable to load D2.3 memory.",path,
  "Choose a local oel.d2.memory.v1 export up to 32 MiB with valid links."}],rust];
panel[{},_] := hint["The memory has no records yet."];
panel[all_List,path_] := DynamicModule[{history = all,total = Length[all],n = Length[all],
    selected = 1, q = "",scope = "All",tab = "Evidence"},
  Column[{
    Row[{hint["History through   "],Button["Previous",n = Max[1,n-1]],
      If[total > 1,Slider[Dynamic[n],{1,total,1},ImageSize -> 250],Spacer[8]],
      Button["Next",n = Min[total,n+1]],Button["Latest",n = total],Spacer[18],
      Dynamic[title[Row[{n," / ",total}]]]}],
    Dynamic[With[{a = Take[history,n]},counts[a,protected[a]]],TrackedSymbols :> {n}],
    Row[{hint["Filter   "],PopupMenu[Dynamic[scope],scopes],Spacer[14],
      hint["Search   "],InputField[Dynamic[q],String,FieldSize -> 22,ContinuousAction -> True],
      Button["Clear",q = "";scope = "All"]}],
    SetterBar[Dynamic[tab],tabs],
    Dynamic[Module[{a = Take[history,n],pins,rows,ids,i},
      pins = protected[a];
      rows = Select[a,matches[#,scope,StringTrim[q],pins] &];
      If[rows === {},hint["No matching records yet. Clear the filters or move the slider forward."],
        ids = Lookup[rows,"seq"]; i = If[MemberQ[ids,selected],selected,Last[ids]];
        Column[{
          Row[{With[{choices = ids},PopupMenu[Dynamic[If[MemberQ[choices,selected],selected,Last[choices]],(selected = #) &],
            MapThread[Rule,{choices,label /@ rows}]]],Spacer[15],hint[Row[{Length[rows]," matches"}]]}],
          details[a,a[[i]],tab,Function[j,selected = j; scope = "All"; q = ""],pins]
        },Spacings -> 1]]],TrackedSymbols :> {n,selected,q,scope,tab}],
    Tooltip[hint["Read-only export     " <> FileNameTake[path]],path]
    },Spacings -> 1]];
D2MemoryView[path_String:snapshot] := panel[readData[path],path];
End[];
EndPackage[];
