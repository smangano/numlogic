(* wolframscript -file notebooks/tests/transient-explorer.wls *)
here = DirectoryName[DirectoryName[ExpandFileName[$InputFileName]]];
cwd = Directory[];
nb = Get[FileNameJoin[{here, "TransientComparison.nb"}]];
Get[FileNameJoin[{here, "TransientExplorer.wl"}]];
Begin["TransientExplorer`Private`"];
check[name_, ok_] := If[TrueQ[ok], Print["OK   ", name], Print["FAIL ", name, "   ", Short[ok]]; Exit[1]];
check["package loads", loaded];
check["relative launcher and saved plot", Head[nb] === Notebook && !FreeQ[nb, _DynamicModuleBox] &&
  !FreeQ[nb, "\"TransientExplorer.wl\""] && Count[nb, _DiskBox, Infinity] == 256 && Directory[] == cwd];
check["selectors", Head[ToBoxes[TransientExplorer[]]] === DynamicModuleBox];
check["16 machines, 2 widths and 32 starts each", Length[panels] == 32 && Length[proofs] == 16 &&
  AllTrue[Values[panels], Lookup[#["all"], "i"] == Range[0, 31] &]];
check["unresolved and overlap groups", Total[Lookup[Lookup[Values[panels], "status"], "overlap", 0]] == 207 &&
  Total[Lookup[Lookup[Values[panels], "status"], "unresolved", 0]] == 448];
check["flat width and a small interpolated ratio", MissingQ[panels[{"29132", 512}]["medians"]["w16"]] &&
  7/10^11 < panels[{"29132", 512}]["medians"]["u16"] < 8/10^11];
check["315 seed 0", Lookup[First[panels[{"315", 1024}]["all"]], {"growth", "mu", "first"}] == {154, 2097, 2099}];
check["315 and 14247 overlap", panels[{"315", 512}]["sample"] === {} && panels[{"14247", 1024}]["sample"] === {}];
check["29132 audit changed", panels[{"29132", 1024}]["audit8"]["unresolved"] == 4 &&
  panels[{"29132", 1024}]["status"]["before"] == 17];
check["sampled basins", panels[{"315", 1024}]["cycles"][2] === {32, 20} &&
  panels[{"3x-1", 512}]["cycles"] === <|1 -> {5, 1}, 3 -> {13, 1}, 11 -> {14, 1}|>];
check["escape scopes", proofLabel["29127"] =!= proofLabel["20918"] && proofLabel["3x+1"] == "Open"];
check["every source exists", AllTrue[DeleteCases[Flatten[Lookup[Values[proofs], {"source", "limitSource"}]], ""],
  FileExistsQ[FileNameJoin[{here, "..", First[StringSplit[#, "#"]]}]] &]];

doPair[a_, b_, n_] := {panels[{a, n}], panels[{b, n}]};
check["paired differences reproduce the eight reported counts",
  Table[Count[differences[doPair["1494", "3x+1", n], k], _?Negative], {n, widths}, {k, ratios}] ==
    {{26, 32, 32, 32}, {20, 32, 32, 32}}];
check["pair eligibility", differences[doPair["1611", "20358", 512], "drift"] === {} &&
  Length[differences[doPair["315", "1494", 1024], "growth"]] == 21 &&
  Length[differences[doPair["315", "14247", 512], "first"]] == 32 &&
  differences[doPair["29132", "1494", 1024], "w16"] === {}];

(* Compare every median with the independently generated CSVs. *)
same[x_, ""] := MissingQ[x];
same[x_, text_String] := NumberQ[x] && Abs[x - number[text]] < 10^-10;
check["all profiles", AllTrue[rows["profiles.csv"], Function[r, With[{p = panels[{r["machine"], integer[r["n"]]}]},
  Length[p["sample"]] == integer[r["count"]] && p["group"] == r["status"] &&
    AllTrue[DeleteCases[windowKeys, "growth"], same[p["medians"][#], r[#]] &]]]]];
check["all recurrence medians", AllTrue[rows["timing.csv"], Function[r, With[{p = panels[{r["machine"], integer[r["n"]]}]},
  same[p["medians"]["mu"], r["median_entry"]] && same[p["medians"]["first"], r["median_repeat"]]]]]];

render[a_, b_, n_, v_, k_, i_] := Check[Module[{body = show[a, b, n, v, k, i]},
  Head[body] === Column && FreeQ[ToBoxes[body], _Missing | $Failed]], False];
check["all ordered pairs and widths", And @@ Flatten[Table[
  render[a, b, n, 1, "w16", 0], {a, machines}, {b, machines}, {n, widths}]]];
check["all views and seed measures", And @@ Flatten[Table[
  And @@ (render[a, b, n, 2, #, 31] & /@ Keys[metrics]) &&
  render[a, b, n, 3, "w16", 0] && render[a, b, n, 4, "w16", 0],
  {a, machines}, {b, {"1494", "29127"}}, {n, widths}]]];
check["no defined points", render["13814", "14247", 512, 2, "w16", 0] &&
  render["20918", "29127", 1024, 2, "w16", 0]];
End[];
Exit[0];
