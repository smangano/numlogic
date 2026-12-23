(* Run with wolframscript -file notebooks/tests/research-atlas.wls *)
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
current[] := subset[cached[st["code"],"python3"],st];
check["loaded 1494", AssociationQ[cached[1494,"python3"]]];
click["1494   Width audit"];
check["width search", Lookup[current[],"title"] === {"SmallMachineWidthAudit"}];
choose["copy_obstruction"];
check["declaration jump", StringStartsQ[lines[First[current[]]["path"]][[st["focus"]]],"theorem copy_obstruction"]];
click["Map"]; check["map", st["map"]];
click["audit_methods.py"];
check["runner jump", st["jump"] == "claude/machines/audit_methods.py" &&
  reference[cached[1494,"python3"],st["jump"]]["kind"] == "Audit" && !st["map"]];
choose["audit_families.py"];
check["helper jump", st["jump"] == "claude/machines/audit_families.py"];
click["‹ Results"]; click["Clear"];
click["Board  " <> ToString[Length[AtlasSearch[cached[1494,"python3"],"","Board"]]]];
click["Via script"];
setQuery = First@Cases[render[],InputField[Dynamic[_,fn_],String,___] :> fn,Infinity];
setQuery["No lock at any width"];
check["indirect review", AnyTrue[current[],#["via"] &&
  MemberQ[#["related"],"claude/review/checks/no_lock_any_width.py"] &]];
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
click["‹ Results"]; click["Refresh"];
check["cache reset", $pages === <||> && $lines === <||> && st === initial[1494]];

Do[
  d = AtlasIndex[id];
  If[FailureQ[d],Print[d];Exit[1]];
  check["line references for " <> ToString[id],
    d["code"] == id && d["records"] =!= {} &&
    AllTrue[d["records"], #["end"] <= Length[lines[#["path"]]] &&
      AllTrue[Join[#["audits"],#["related"]],FileExistsQ[local[#]] &] &]],
  {id,Lookup[cat,"code"]}];
End[];
Exit[0];
