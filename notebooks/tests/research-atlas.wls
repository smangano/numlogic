(* Run with wolframscript -file notebooks/tests/research-atlas.wls.
   Use ASCII escapes here even when the package label contains a Unicode character. *)
here = DirectoryName[DirectoryName[ExpandFileName[$InputFileName]]];
Get[FileNameJoin[{here,"ResearchAtlas.wl"}]];
Begin["ResearchAtlas`Private`"];
check[name_, ok_] := If[TrueQ[ok], Print["OK   ",name], Print["FAIL ",name, "   ",Short[ok]]; Exit[1]];
cat = AtlasMachines[];
check["catalog and guide", Length[cat] == 24 && DuplicateFreeQ[Lookup[cat,"code"]] &&
  AllTrue[cat, MemberQ[{"Open","Solved"}, #["status"]] && #["guideLine"] > 1 &]];
check["validation", FailureQ[AtlasIndex[-1]] && FailureQ[decode["{}",1]] &&
  !validPath["../outside.py"] && !validPath["/untracked.lean"]];
check["permalinks", With[{d = <|"dirty" -> {"notes/a.md"}, "revision" -> StringRepeat["a",40]|>},
  url[d,"notes/a.md",8] == "" && StringEndsQ[url[d,"notes/b.md",8], "notes/b.md#L8"]]];
check["live control", Head[ToBoxes[ResearchAtlas[]]] === DynamicModuleBox];
fixture = <|"records" -> {
  <|"kind"->"Board", "timestamp"->"2024-02-28 23:59"|>,
  <|"kind"->"Board", "timestamp"->"2024-02-29 00:00"|>,
  <|"kind"->"Lean", "timestamp"->"2024-02-29 23:59"|>,
  <|"kind"->"Lean", "timestamp"->"2024-03-01 00:00"|>, <|"kind"->"Board"|>}|>;
check["inclusive UTC leap day", AtlasSearch[fixture,"",All,"2024-02-29","2024-02-29"] ===
  fixture["records"][[{2,3}]]];
check["open endpoints and undated records", Length[AtlasSearch[fixture]] == 5 &&
  AtlasSearch[fixture,"","Board","2024-02-29"] === fixture["records"][[{2}]] &&
  AtlasSearch[fixture,"",All,"","2024-02-29"] === Take[fixture["records"],3]];
check["invalid date ranges", FailureQ[AtlasSearch[fixture,"",All,"2026-02-29"]] &&
  FailureQ[AtlasSearch[fixture,"",All,"","May 1"]] &&
  FailureQ[AtlasSearch[fixture,"",All,"2024-03-01","2024-02-29"]]];

(* Exercise actual callbacks, including held button and menu bodies. *)
st = initial[1494];
render[] := screen[st,"python3",Function[ev,st=dispatch[st,ev]]];
click[label_] := Module[{bs = Cases[render[],
    Button[b_,a_,___] /; !FreeQ[b,label] :> HoldComplete[a],Infinity]},
  If[bs === {}, Print["Missing button ",label]; Exit[1]];
  ReleaseHold[First[bs]]];
choose[label_] := Module[{menus = Cases[render[],_ActionMenu,Infinity], choices},
  choices = Cases[menus, RuleDelayed[label,a_] :> HoldComplete[a], Infinity];
  If[choices === {}, Print["Missing menu item ",label]; Exit[1]];
  ReleaseHold[First[choices]]];
current[] := subset[dateRows[cached[st["code"],"python3"]["records"],st["from"],st["through"]],st];
selectResult[test_] := Module[{pos = FirstPosition[test /@ current[], True]},
  If[MissingQ[pos], Print["No matching result for ",st["query"]]; Exit[1]];
  st = move[st,<|"pick" -> First[pos]|>]];
check["loaded 1494", AssociationQ[cached[1494,"python3"]]];
sample = First[cached[1494,"python3"]["records"]];
partial = decode[ExportString[<|"schema"->1,"code"->1494,"revision"->"","dirty"->{},
  "skippedFiles"->{"unreadable.py"}, "records"->{
    Join[sample, <|"path"->"unsafe name.py"|>], Join[sample,<|"path"->"../outside.py"|>],
    Join[sample,<|"audits"->{"check.py","bad name.py"}, "related"->{"../x.py"}|>]}|>,"RawJSON"],1494];
check["count skipped rows and files", Length[partial["records"]] == 1 && partial["skippedRows"] == 2 &&
  partial["skippedFiles"] === {"unreadable.py"} && Head[omissions[partial]] === Tooltip];
check["keep valid siblings of bad links", partial["skippedLinks"] == 2 &&
  partial["records"][[1,"audits"]] === {"check.py"} && partial["records"][[1,"related"]] === {}];
click["1494   Width audit"];
selectResult[#["title"] === "SmallMachineWidthAudit" &];
widthFile = current[][[st["pick"],"path"]];
check["width search", widthFile === "lean/SmallMachineWidthAudit.lean"];
choose["copy_obstruction"];
check["declaration jump", StringStartsQ[lines[widthFile][[st["focus"]]],"theorem copy_obstruction"]];
click["Map"]; check["map", st["map"]];
click["audit_methods.py"];
check["runner jump", st["jump"] == "claude/machines/audit_methods.py" &&
  reference[cached[1494,"python3"],st["jump"]]["kind"] == "Audit" && !st["map"]];
choose["audit_families.py"];
check["helper jump", st["jump"] == "claude/machines/audit_families.py"];
click["\:2039 Results"]; click["Clear"];
click["Board  " <> ToString[Length[AtlasSearch[cached[1494,"python3"],"","Board"]]]];
click["Via script"];
setQuery = First@Cases[render[],InputField[Dynamic[_,fn_],String,___] :> fn,Infinity];
setQuery["No lock at any width"];
selectResult[MemberQ[#["related"],"claude/review/checks/no_lock_any_width.py"] &];
check["indirect review", current[][[st["pick"],"via"]]];
review = current[][[st["pick"]]];
day = StringTake[review["timestamp"],10];
check["visible posting time", !FreeQ[render[],dateLabel[review]] && review["timeSource"] == "Posted"];
{setFrom, setThrough} = Rest@Cases[render[],InputField[Dynamic[_,fn_],String,___] :> fn,Infinity];
setFrom[day]; setThrough[day];
check["date controls combine with text and route", st["pick"] == 1 && MemberQ[current[],review] &&
  AllTrue[current[], #["via"] && StringStartsQ[#["timestamp"],day] &] &&
  !FreeQ[render[],dateLabel[review]]];
setFrom["2000-01-01"]; setThrough["2000-01-01"];
check["empty date range", Check[!FreeQ[render[],"Board  0"] && current[] === {},False]];
setFrom[day];
check["reversed range feedback", Check[!FreeQ[render[],"From must be on or before Through."],False]];
click["All dates"];
check["clear dates only", st["from"] == "" && st["through"] == "" &&
  st["route"] == "Via script" && st["query"] == "No lock at any width"];
selectResult[# === review &];
choose["no_lock_any_width.py"];
check["script jump", st["jump"] == "claude/review/checks/no_lock_any_width.py"];
click["40374   Lock review"];
check["direct review", AnyTrue[current[],!#["via"] &]];
click["13815   Search correction"];
check["search inside entry", AnyTrue[current[],termHits[#,"screens disagreed"] =!= {} &]];
click["13814   Termination"];
check["termination", MemberQ[Lookup[current[],"title"],"SmallMachine13814Termination"]];
click["Clear"]; click["Next"]; check["page",st["pick"] == perPage+1];
click["Prev"]; check["previous page",st["pick"] == 1];
setCode = First@Cases[render[],PopupMenu[Dynamic[_,fn_],___] :> fn,Infinity];
setCode[1494]; check["machine selector",st === initial[1494]];
click["Family 035010"];
check["family jump", st["jump"] == guide];
click["\:2039 Results"]; click["Refresh"];
check["cache reset", $pages === <||> && $lines === <||> && st === initial[1494]];

Do[
  d = AtlasIndex[id];
  If[FailureQ[d],Print[d];Exit[1]];
  check["line references for " <> ToString[id],
    d["code"] == id && d["records"] =!= {} &&
    AllTrue[d["records"], StringLength[#["timestamp"]] == 16 &&
      #["end"] <= Length[lines[#["path"]]] &&
      AllTrue[Join[#["audits"],#["related"]],FileExistsQ[local[#]] &] &]],
  {id,Lookup[cat,"code"]}];
End[];
Exit[0];
