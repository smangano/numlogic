(* ::Package:: *)

BeginPackage["ResearchAtlas`"];
ResearchAtlas::usage = "ResearchAtlas[1494] opens the evidence browser for one of the 24 three-state representatives. Use the machine menu to switch.";
AtlasIndex::usage = "AtlasIndex[code] builds a fresh index from the checkout. Inspect skippedFiles, skippedRows and skippedLinks for omissions. Supply \"PythonExecutable\" -> path to choose another Python 3.9+ interpreter.";
AtlasSearch::usage = "AtlasSearch[index, text, kind, from, through] searches indexed titles, declarations and source text. The kind is All or \"Notes\", \"Board\", \"Lean\", \"Audit\", \"Python\", \"Census\". Optional dates are inclusive UTC days in YYYY-MM-DD format. Use \"\" for an open end.";
AtlasMachines::usage = "AtlasMachines[] lists the original 24 codes, their rule keys and the status recorded in the local family guide.";
Begin["`Private`"];

root = DirectoryName[DirectoryName[ExpandFileName[$InputFileName]]];
kinds = {"Notes", "Board", "Lean", "Audit", "Python", "Census"};
guide = "notes/small-machine-families.md";
$pages = <||>; $lines = <||>;
bad[msg_] := Failure["Atlas", <|"MessageTemplate" -> msg|>];
validPath[p_] := StringQ[p] && StringMatchQ[p,
   RegularExpression["[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*\\.(?:lean|md|py)"]] &&
   FreeQ[StringSplit[p, "/"], "." | ".."];
local[p_] := FileNameJoin[Prepend[StringSplit[p, "/"], root]];
readLines[p_] := Module[{s},
  If[!validPath[p], Return[{}]];
  s = Quiet[Check[Import[local[p], "Text", CharacterEncoding -> "UTF8"], $Failed]];
  If[!StringQ[s], {}, StringSplit[StringReplace[s, "\r\n" -> "\n"], "\n", All]]
];
lines[p_] := If[KeyExistsQ[$lines, p], $lines[p], $lines[p] = readLines[p]];
clear[] := ($pages = <||>; $lines = <||>);

(* The last column of the family guide names either the remaining representatives
   or proof links. Avoid interpreting digits inside a link target as a status. *)
guideRow[rec_, source_] := Module[{key = rec["family"], id = rec["code"], n, cell, status},
  n = Select[Range[Length[source]], StringStartsQ[source[[#]], "| " <> key <> " |"] &];
  cell = If[Length[n] == 1, StringTrim[Last[StringSplit[source[[First[n]]], "|"]]], ""];
  status = Which[
    StringStartsQ[cell, "[solved]("] || StringContainsQ[cell, "[" <> ToString[id] <> " solved]("], "Solved",
    StringStartsQ[cell, "[" <> ToString[id] <> "]("] ||
      MemberQ[StringTrim /@ StringSplit[cell, ","], ToString[id]], "Open",
    True, "Unlisted"];
  <|"code" -> id, "family" -> key, "status" -> status,
    "guideLine" -> If[Length[n] == 1, First[n], 1]|>
];
AtlasMachines[] := Module[{catalog, source},
  catalog = Quiet[Check[Import[local["results/small-machine-arithmetic.json"], "RawJSON"], $Failed]];
  If[!AssociationQ[catalog] || !ListQ[catalog["machines"]],
    Return[bad["Cannot read results/small-machine-arithmetic.json. Open the notebook in the numlogic checkout."]]];
  source = readLines[guide];
  SortBy[guideRow[#, source] & /@ catalog["machines"], #["code"] &]
];

validRow[r_] := AssociationQ[r] && MemberQ[kinds, r["kind"]] && validPath[r["path"]] &&
  AllTrue[{r["title"], r["detail"]}, StringQ] && BooleanQ[r["via"]] &&
  IntegerQ[r["line"]] && IntegerQ[r["end"]] && 1 <= r["line"] <= r["end"] &&
  ListQ[r["hits"]] && AllTrue[r["hits"], IntegerQ[#] && r["line"] <= # <= r["end"] &] &&
  AllTrue[Lookup[r, {"imports", "audits", "theorems", "related"}], ListQ[#] && AllTrue[#, StringQ] &];
decode[raw_, id_] := Module[{d = Quiet[Check[ImportString[raw, "RawJSON"], $Failed]], rows, omitted = 0, keep},
  If[!AssociationQ[d] || d["schema"] =!= 1 || d["code"] =!= id ||
    !StringQ[d["revision"]] || !ListQ[d["dirty"]] || !AllTrue[d["dirty"], StringQ] ||
    !ListQ[d["skippedFiles"]] || !AllTrue[d["skippedFiles"],StringQ] || !ListQ[d["records"]],
    Return[bad["Invalid Atlas data. Check that the two Python tools match this notebook."]]];
  (* A bad link should not hide the module or board entry that mentions it. *)
  keep[paths_] := With[{ok = Select[paths,validPath]}, omitted += Length[paths]-Length[ok]; ok];
  rows = Select[d["records"],validRow];
  d["skippedRows"] = Length[d["records"]] - Length[rows];
  d["records"] = Map[Function[r,Join[r,<|"audits"->keep[r["audits"]], "related"->keep[r["related"]]|>]], rows];
  d["skippedLinks"] = omitted;
  d
];

Options[AtlasIndex] = {"PythonExecutable" -> "python3"};
AtlasIndex[id_Integer, OptionsPattern[]] /; id >= 0 := Module[
  {py = OptionValue["PythonExecutable"], proc, script = FileNameJoin[{root, "tools", "atlas_notebook.py"}]},
  If[!StringQ[py] || py == "" || !FileExistsQ[script], Return[bad["Check the Python executable and tools/atlas_notebook.py."]]];
  proc = Quiet[Check[RunProcess[{py, "-B", script, IntegerString[id]}, All,
    ProcessDirectory -> root, ProcessEnvironment -> <|"GIT_CONFIG_COUNT" -> "0", "PATH" -> Environment["PATH"]|>], $Failed]];
  If[!AssociationQ[proc], Return[bad["Python could not start. Set \"PythonExecutable\" to the path of a Python 3.9+ interpreter."]]];
  If[proc["ExitCode"] =!= 0, Return[bad["Index generation failed. " <> StringTake[StringTrim[proc["StandardError"]], UpTo[360]]]]];
  $lines = <||>;
  decode[proc["StandardOutput"], id]
];
AtlasIndex[___] := bad["Choose a nonnegative integer code."];
cached[id_, py_] := Module[{key = {id, py}},
  If[KeyExistsQ[$pages, key], $pages[[Key[key]]],
     With[{data = AtlasIndex[id, "PythonExecutable" -> py]}, AssociateTo[$pages, key -> data]; data]]
];

(* Keep the search within a board entry or the Markdown section containing a hit.
   In a source module search the complete file, including helper definitions. *)
span[r_, src_] := If[MemberQ[{"Board","Notes"},r["kind"]],
  {r["line"], Min[Length[src],r["end"]]}, {1,Length[src]}];
termHits[r_, term_] := Module[{src = lines[r["path"]], bounds},
  bounds = span[r, src];
  Select[Range @@ bounds, StringContainsQ[src[[#]], term, IgnoreCase -> True] &]
];
matches[r_, term_] := StringContainsQ[StringRiffle[Join[{r["title"], r["detail"], r["path"]},
    r["theorems"], r["imports"], r["audits"]], " "], term, IgnoreCase -> True] ||
    termHits[r, term] =!= {};
(* Check the round trip because DateObject normalizes e.g. February 30 into March. *)
validDay[day_] := StringMatchQ[day, RegularExpression["[0-9]{4}-[0-9]{2}-[0-9]{2}"]] &&
  Quiet[DateString[DateObject[FromDigits /@ StringSplit[day, "-"], TimeZone -> 0],
    {"Year","-","Month","-","Day"}, TimeZone -> 0]] === day;
dateRows[rows_, from_, through_] := Module[{lo = StringTrim[from], hi = StringTrim[through]},
  If[lo === "" && hi === "", Return[rows]];
  If[!AllTrue[{lo, hi}, # === "" || validDay[#] &],
    Return[bad["Enter a valid date as YYYY-MM-DD or leave the field blank."]]];
  If[lo === "", lo = "0000-01-01"];
  If[hi === "", hi = "9999-12-31"];
  If[!OrderedQ[{lo, hi}], Return[bad["From must be on or before Through."]]];
  Select[rows, Function[r, With[{stamp = Lookup[r, "timestamp", ""]},
    StringQ[stamp] && StringLength[stamp] >= 10 && OrderedQ[{lo, StringTake[stamp, 10], hi}]]]]
];
AtlasSearch[data_Association, text_String:"", kind_:All, from_String:"", through_String:""] :=
 Module[{term = StringTrim[text], rows = dateRows[data["records"], from, through]},
  If[FailureQ[rows], Return[rows]];
  If[kind =!= All, rows = Select[rows, #["kind"] === kind &]];
  If[term === "", rows, Select[rows, matches[#, term] &]]
];
AtlasSearch[f_Failure, ___] := f;

(* Navigation is pure data. A file jump is local text only, never evaluation. *)
initial[id_] := <|"code" -> id, "kind" -> "Notes", "query" -> "", "route" -> "All",
  "from" -> "", "through" -> "", "pick" -> 1, "focus" -> 0, "jump" -> "", "map" -> False|>;
move[state_, change_] := Which[
  KeyExistsQ[change, "code"], Join[initial[change["code"]], change],
  AnyTrue[{"kind", "query", "route", "from", "through"}, KeyExistsQ[change, #] &],
    Join[state, <|"pick" -> 1, "focus" -> 0, "jump" -> "", "map" -> False|>, change],
  KeyExistsQ[change, "pick"] || KeyExistsQ[change, "jump"],
    Join[state, <|"focus" -> 0, "jump" -> "", "map" -> False|>, change],
  KeyExistsQ[change, "focus"], Join[state, <|"map" -> False|>,change],
  True, Join[state, change]];
subset[rows_, s_] := Module[{rs = AtlasSearch[<|"records" -> rows|>, s["query"], s["kind"]]},
  Which[
    s["kind"] === "Notes", SortBy[rs, -Length[#["hits"]] &],
    s["kind"] === "Board" && s["route"] =!= "All",
    Select[rs, #["via"] === (s["route"] === "Via script") &],
    s["kind"] === "Census", SortBy[rs, !StringStartsQ[#["title"],"Tip"] &],
    True, rs]
];
reference[d_, path_, n_:1] := SelectFirst[Reverse[d["records"]], #["path"] == path && #["kind"] =!= "Notes" &,
  <|"path" -> path, "title" -> FileNameTake[path], "kind" -> "Source", "line" -> n,
    "end" -> n, "detail" -> "Local reference", "via" -> False, "hits" -> {n},
    "imports" -> {}, "audits" -> {}, "theorems" -> {}, "related" -> {}|>];
url[d_, path_, n_] := If[validPath[path] && StringMatchQ[d["revision"], RegularExpression["[a-fA-F0-9]{40}"]] &&
  !MemberQ[d["dirty"], path], "https://github.com/smangano/numlogic/blob/" <>
    d["revision"] <> "/" <> path <> "#L" <> ToString[n], ""];

(* Small, composable front-end controls. A button sends a patch to the viewer. *)
ink = RGBColor["#142F42"]; teal = RGBColor["#006A66"]; tint = RGBColor["#E5F4EF"];
muted = RGBColor["#496174"]; rule = RGBColor["#CFDDE1"]; paper = RGBColor["#F3F7F9"];
ochre = RGBColor["#965111"];
sans[x_, size_:12, color_:ink] := Style[x, FontFamily -> "Helvetica", FontSize -> size, FontColor -> color];
mono[x_, size_:11, color_:ink] := Style[x, FontFamily -> "Menlo", FontSize -> size, FontColor -> color];
clip[str_String, n_] := If[StringLength[str] > n, StringTake[str, n-1] <> "…", str];
tile[expr_, bg_, x_:8, y_:5] := Framed[expr, Background -> bg, FrameStyle -> None,
   FrameMargins -> {{x,x},{y,y}}, RoundingRadius -> 4];
action[label_, patch_, send_, active_:False] := Button[
   tile[sans[label, 12, If[active, White, teal]], If[active, teal, paper]],
   send[patch], Appearance -> None, Method -> "Queued"];
section[title_] := Style[sans[title, 11, muted], Bold];
tag[r_] := Switch[r["kind"], "Board", If[TrueQ[r["via"]], "Via script", "Direct"],
  "Census", r["detail"], "Notes", r["detail"], _, r["kind"]];
shortTitle[r_] := StringReplace[r["title"], StartOfString ~~ "SmallMachine" -> ""];
dateLabel[r_] := With[{stamp = Lookup[r, "timestamp", ""]},
  If[StringQ[stamp] && stamp =!= "", Lookup[r, "timeSource", ""] <> "   " <> stamp <> " UTC",
    "Date unavailable"]];
buttonRow[r_, pos_, s_, send_] := With[
  {selected = pos == s["pick"], label = shortTitle[r], kind = tag[r]},
  Button[tile[Pane[Column[{
       Tooltip[sans[clip[label, 41], 12, If[selected, teal, ink]], label],
       sans[clip[kind,36] <> "    ·    L" <> ToString[r["line"]], 10, muted],
       sans[dateLabel[r], 10, muted]
    }, Spacings -> .25], {260, 48}, Alignment -> {Left, Center}], If[selected,tint, White], 8, 4],
    send[<|"pick" -> pos|>], Appearance -> None, Method -> "Queued"]
];
perPage = 6;
listPanel[rs_, s_, send_] := Module[{n = Length[rs], lo, hi},
  lo = 1 + perPage Quotient[Max[0,s["pick"]-1], perPage]; hi = Min[n, lo+perPage-1];
  Column[{
    Grid[{{Pane[section[If[n == 0, "NO RESULTS", ToString[lo] <> "–" <> ToString[hi] <> " OF " <> ToString[n]]], 147],
      If[lo > 1, action["Prev", <|"pick" -> lo-perPage|>, send], Pane["", 43]],
      If[hi < n, action["Next", <|"pick" -> hi+1|>, send], Pane["", 43]]}}, Alignment -> Left],
    If[n == 0, sans["Try a shorter phrase or another view.", 12, muted],
      Column[Table[buttonRow[rs[[i]], i, s, send], {i,lo,hi}], Spacings -> .15]]
  }, Spacings -> .75]
];

(* Jump to related modules without losing the selected search result. *)
pathMenu[label_, paths_, send_] := If[paths === {}, Nothing,
  ActionMenu[tile[sans[label <> "  " <> ToString[Length[paths]] <> "   ▾", 12, teal], tint],
    Map[Function[p, With[{target = p}, FileNameTake[target] :> send[<|"jump" -> target|>]]], paths],
    Appearance -> None, Method -> "Queued"]];
dependencies[r_] := Select["lean/" <> # <> ".lean" & /@ r["imports"],
   validPath[#] && FileExistsQ[local[#]] &];
relations[r_, s_, send_] := Module[{deps = dependencies[r], nav},
  nav = {pathMenu["Imports", deps, send], pathMenu["Audit candidates", r["audits"], send],
    pathMenu[If[r["via"], "Scripts", "Helpers"], r["related"], send],
    If[deps =!= {} || r["audits"] =!= {},
      action[If[s["map"],"Source","Map"], <|"map" -> !s["map"]|>,send,s["map"]], Nothing]};
  If[nav === {}, Nothing, Row[nav, Spacer[6]]]
];
(* A single hop distinguishes script mentions from actual direct imports. *)
nodes[paths_, send_] := If[paths === {}, sans["None indexed",11,muted],
  Column[Map[Function[p, Tooltip[action[clip[StringDelete[FileNameTake[p],
    StartOfString ~~ "SmallMachine"],23], <|"jump" -> p|>,send], p]], paths], Spacings -> .45]];
connectionMap[r_, send_] := Pane[Column[{
  Grid[{{section["AUDIT SCRIPTS"],"",section["LEAN MODULE"],"",section["DIRECT IMPORTS"]},
        {nodes[r["audits"],send], sans["mention →",11,ochre],
         Tooltip[tile[sans[clip[shortTitle[r],20],12,teal],tint],r["path"]],
         sans["imports →",11,teal],nodes[dependencies[r],send]}},
    Alignment -> {Center,Center},Spacings -> {.75,1.1}],
  sans["Select a file to inspect its source. A mention alone cannot establish which checks ran.",11,muted]
  },Spacings -> 1.5], {608,245}, Scrollbars -> Automatic, Alignment -> {Left,Center}];
declMenu[r_, src_, send_] := Module[{locs},
  If[r["theorems"] === {}, Return[Nothing]];
  locs = Cases[MapIndexed[Function[{line,j},
    With[{names = StringCases[line, RegularExpression["^(?:private )?(?:theorem|lemma) ([\\w.]+)"] -> "$1"]},
      If[names === {}, Nothing, {First[names],First[j]}]]], src], {_String,_Integer}];
  If[locs === {}, Nothing,
    ActionMenu[tile[sans["Declarations   ▾",12,teal],tint],
      Map[Function[x,With[{n=x[[2]]},x[[1]] :> send[<|"focus"->n|>]]],locs],
      Appearance -> None, Method -> "Queued"]]
];
viewLines[src_, at_, marks_] := Module[{lo, hi, stripe},
  lo = Max[1, at - 3]; hi = Min[Length[src], at + 12];
  stripe = Table[Which[i === at, tint, MemberQ[marks, i], RGBColor["#FFF4DD"], True, White], {i,lo,hi}];
  Pane[Grid[Table[{
    mono[IntegerString[i], 10, If[i == at, teal, muted]],
    Pane[mono[If[src[[i]] === "", " ", clip[src[[i]], 1700]], 11, ink], 526]
    }, {i,lo,hi}], Alignment -> {{Right,Left}, Top}, Background -> {None, stripe},
    Spacings -> {1.1,.45}], {608, 245}, Scrollbars -> {False, True}, Alignment -> {Left,Top}]
];
sourcePanel[d_, r_, s_, send_] := Module[
  {path = r["path"], src, q, marks, at, address, before, after, links, info, target, actions},
  src = lines[path];
  If[src === {} || Length[src] < r["end"],
    Return[Column[{sans["Source unavailable. Refresh the index after changing files.", 13, ochre],
      mono[path], action["Back to results", <|"jump" -> ""|>, send]}]]];
  q = StringTrim[s["query"]];
  marks = If[q =!= "" && s["jump"] === "", termHits[r,q], {}];
  If[marks === {}, marks = r["hits"]];
  at = Clip[If[s["focus"] > 0, s["focus"], If[marks === {}, r["line"], First[marks]]], {1, Length[src]}];
  before = Select[marks, # < at &]; after = Select[marks, # > at &];
  address = path <> ":" <> ToString[at]; target = url[d, path, at];
  links = {declMenu[r,src,send],relations[r,s,send]};
  info = Which[r["kind"] === "Audit", "Source markers only. Inspect the runner and its helpers before claiming a replay.",
     r["via"], "This entry cites a script that names the machine. Check the scope in the text.",
     r["kind"] === "Census", "A tip is a census without a later importing census in this index.",
     r["kind"] === "Lean", "Names come from the module. A declaration can apply to a different machine.",
     True, ""];
  actions = {
    action["−10", <|"focus" -> Max[1,at-10]|>,send],
    action["+10", <|"focus" -> Min[Length[src],at+10]|>,send],
    If[before =!= {}, action["Prev hit", <|"focus" -> Last[before]|>,send], Nothing],
    If[after =!= {}, action["Next hit", <|"focus" -> First[after]|>,send], Nothing],
    With[{ref = address}, Button[tile[sans["Copy reference",12,teal], paper],
      CopyToClipboard[ref], Appearance -> None, Method -> "Queued"]],
    If[target === "", sans["Local source",11,muted], Hyperlink["GitHub ↗", target]]};
  Column[{
    Row[{If[s["jump"] =!= "", action["‹ Results", <|"jump" -> ""|>,send], Nothing],
      section[ToUpperCase[r["kind"]]], mono[clip[address,68],11,teal]},Spacer[9]],
    Tooltip[Pane[Style[sans[clip[r["title"],112],15], Bold],600], r["title"]],
    If[r["kind"] === "Board" || r["kind"] === "Source", Nothing, sans[dateLabel[r],11,muted]],
    Tooltip[Pane[sans[clip[r["detail"],156],11,muted],600], r["detail"]],
    If[links === {}, Nothing, Row[links,Spacer[6]]],
    If[info === "", Nothing, sans[info,11,If[r["via"],ochre,muted]]],
    If[s["map"],connectionMap[r,send],viewLines[src, at, marks]],
    If[s["map"],action["Return to source",<|"map"->False|>,send],Row[actions,Spacer[6]]]
  },Spacings -> .65]
];

(* The selector, topic links and source browser share a single small state.
   The full index and source files live only in this kernel. *)
exampleBar[send_] := Row[{
  section["EXPLORE"],
  action["1494   Width audit", <|"code" -> 1494, "kind" -> "Lean", "query" -> "copy_obstruction"|>, send],
  action["13815   Search correction", <|"code" -> 13815, "kind" -> "Board", "query" -> "screens disagreed"|>, send],
  action["40374   Lock review", <|"code" -> 40374, "kind" -> "Board", "query" -> "No lock at any width"|>, send],
  action["1494   Via script", <|"code" -> 1494, "kind" -> "Board", "route" -> "Via script",
     "query" -> "No lock at any width"|>, send],
  action["13814   Termination", <|"code" -> 13814, "kind" -> "Lean", "query" -> "SmallMachine13814Termination"|>, send]
}, Spacer[9]];
menu[cat_, s_, send_] := PopupMenu[Dynamic[s["code"], Function[v,send[<|"code"->v|>]]],
  (#["code"] -> (ToString[#["code"]] <> "    " <> #["status"])) & /@ cat, ImageSize -> 152];
top[cat_, d_, s_, send_] := Module[{rec, siblings, tip, rev, counts, open},
  rec = SelectFirst[cat, #["code"] == s["code"] &];
  siblings = Select[cat, #["family"] === rec["family"] && #["code"] != rec["code"] &];
  tip = Select[d["records"], #["kind"]==="Census" && StringStartsQ[#["title"],"Tip"] &];
  open = Count[Lookup[cat, "status"],"Open"];
  counts = If[Length[tip] == 1 && StringEndsQ[tip[[1,"detail"]], " " <> ToString[open] <> " representatives"],
     tip[[1,"detail"]], "Inspect census"];
  rev = If[d["revision"] === "", "Local files", StringTake[d["revision"], UpTo[8]]];
  Grid[{{
    Row[{section["MACHINE"], menu[cat,s,send], action["Family " <> rec["family"], <|"jump"->guide|>, send],
      If[siblings === {},Nothing,Row[Prepend[
         (action[ToString[#["code"]], <|"code"->#["code"]|>,send] & /@ siblings),
         sans["Same rule",11,muted]], Spacer[4]]]}, Spacer[9]],
    Row[{section["CENSUS"], action[counts, <|"kind"->"Census", "query"->""|>,send],
      mono[rev,11,muted], action["Refresh", <|"reload" -> True|>,send]},Spacer[7]]
  }}, Alignment -> {{Left,Right},Center}, ItemSize -> {{Automatic,Automatic},Automatic}, Spacings -> {2,0}]
];

omissions[d_] := Module[{files = d["skippedFiles"], rows = d["skippedRows"], links = d["skippedLinks"]},
  If[files === {} && rows == 0 && links == 0, Return[Nothing]];
  Tooltip[sans[Row[{"Incomplete index    ·    Files skipped ",Length[files],
    "    ·    Rows skipped ",rows,"    ·    Links skipped ",links}], 11, ochre],
    Column[Prepend[Take[files,UpTo[8]], "Some sources or links could not be read. See AtlasIndex for details."]]]
];
view[d_, cat_, s_, send_] := Module[{dated, error, rs, current, opts, id=s["code"], n, tabs},
  If[FailureQ[d], Return[Column[{sans[d["MessageTemplate"],13,ochre],
     action["Retry", <|"reload"->True|>, send]}]]];
  dated = dateRows[d["records"], s["from"], s["through"]];
  error = If[FailureQ[dated], dated["MessageTemplate"], ""];
  If[error =!= "", dated = {}];
  rs = subset[dated,s]; n = Length[rs];
  current = Which[
    s["jump"] =!= "", reference[d,s["jump"],If[s["jump"] === guide,
      SelectFirst[cat, #["code"] == id &]["guideLine"],1]],
    n == 0, None, True, rs[[Min[s["pick"],n]]]];
  opts = Counts[#["kind"] & /@ dated];
  tabs = Prepend[kinds,All];
  Column[{
    top[cat,d,s,send],
    omissions[d],
    Row[Table[action[If[k === All, "All  " <> ToString[Length[dated]],
       k <> "  " <> ToString[Lookup[opts,k,0]]], <|"kind"->k,"route"->"All"|>, send, s["kind"] === k],
       {k,tabs}], Spacer[5]],
    Row[{
      section["FIND"], InputField[Dynamic[s["query"],Function[v,send[<|"query" -> v|>]]],
        String, FieldHint -> "Title, source text or declaration", ImageSize -> 307, ContinuousAction -> False],
      action["Clear", <|"query"->"", "route"->"All", "from"->"", "through"->""|>, send],
      If[s["kind"] === "Board",
       Row[Table[action[route,<|"route"->route|>,send,s["route"]===route],
         {route,{"All","Direct","Via script"}}], Spacer[4]],
       sans["Press Return to search this view.", 11, muted]]
    }, Spacer[8]],
    Row[{
      section["FROM"], InputField[Dynamic[s["from"],Function[v,send[<|"from" -> v|>]]],
        String, FieldHint -> "YYYY-MM-DD", ImageSize -> 120, ContinuousAction -> False],
      section["THROUGH"], InputField[Dynamic[s["through"],Function[v,send[<|"through" -> v|>]]],
        String, FieldHint -> "YYYY-MM-DD", ImageSize -> 120, ContinuousAction -> False],
      action["All dates", <|"from"->"", "through"->""|>,send],
      sans["Inclusive UTC dates. Leave either end blank.", 11, muted]
    }, Spacer[8]],
    If[error =!= "", sans[error, 12, ochre],
    Grid[{{Pane[listPanel[rs,s,send],{288,Automatic},Alignment->{Left,Top}],
      Pane[If[current === None, Column[{
          Style[sans["No matches in this view",16],Bold],
          sans["Search all sources or clear the current filters.",12,muted],
          action["Search all",<|"kind"->All,"route"->"All"|>,send]}],
        sourcePanel[d,current,s,send]],{622,Automatic},Alignment->{Left,Top}]}},
       Dividers -> {{False,rule,False},{rule,rule}}, Alignment -> {Left,Top},
       Spacings -> {1.1,1.15}]],
    exampleBar[send]
  }, Spacings -> 1.05]
];

dispatch[s_, event_] := If[TrueQ[Lookup[event,"reload",False]],
  clear[]; move[s,<|"pick"->1|>], move[s,event]];
screen[s_, py_, send_] := Module[{cat = AtlasMachines[]},
  If[FailureQ[cat], Return[sans[cat["MessageTemplate"],13,ochre]]];
  If[!MemberQ[Lookup[cat,"code"],s["code"]],
    Return[Column[{sans["Choose one of the 24 scanner representatives.",13,ochre],
      action["Open 1494",<|"code"->1494|>,send]}]]];
  view[cached[s["code"],py],cat,s,send]
];
Options[ResearchAtlas] = Options[AtlasIndex];
ResearchAtlas[id_Integer:1494, OptionsPattern[]] := With[{py = OptionValue["PythonExecutable"]},
  DynamicModule[{state = initial[id]},
    Dynamic[screen[state,py,Function[event,state=dispatch[state,event]]],
      TrackedSymbols :> {state}, SynchronousUpdating -> False]]];

End[];
EndPackage[];
