(* ::Package:: *)

BeginPackage["TransientExplorer`"];
TransientExplorer::usage = "TransientExplorer[] compares two of the 16 reference machines on the same 32 seeds at a selected width.";
Begin["`Private`"];

folder = FileNameJoin[{DirectoryName[ExpandFileName[$InputFileName]], "..", "results", "transients"}];
(* Pin the sources so line references keep their meaning. *)
source[path_] := "https://github.com/smangano/numlogic/blob/f171a1614e9191cce3b69219edd2b30ad55c5d45/" <> path;
widths = {512, 1024};
audits = {"before" -> "Before entry", "overlap" -> "Touches cycle", "unresolved" -> "No repeat seen"};
ratios = {"w2", "w16", "u2", "u16"};
metrics = <|"drift" -> "Drift (bits per tick)", "growth" -> "Net change (bits)",
  "peak" -> "Peak gain (bits)", "first_peak" -> "First peak (offset)",
  "above" -> "Ticks above start", "longest" -> "Longest run above start",
  "w2" -> "Bit length, 2 ticks", "w16" -> "Bit length, 16 ticks",
  "u2" -> "Interpolated, 2 ticks", "u16" -> "Interpolated, 16 ticks",
  "mu" -> "Cycle entry (tick)", "first" -> "First repeat (tick)", "period" -> "Least period"|>;
windowKeys = Take[Keys[metrics], 10];
absent = Missing["Unavailable"];
lower[values_] := With[{v = Sort[Select[values, NumberQ]]},
  If[v === {}, absent, v[[Ceiling[Length[v]/2]]]]];

(* The CSV files contain no quoted fields or commas in strings. Reading them
   as text preserves hexadecimal keys, numeric machine names and empty cells. *)
rows[file_] := Module[{lines, table},
  lines = ReadList[FileNameJoin[{folder, file}], String];
  table = Map[StringDrop[#, -1] &, StringCases[StringJoin[#, ","] & /@ lines, RegularExpression["[^,]*,"]], {2}];
  If[!MatrixQ[table, StringQ], Throw["Unequal column counts in " <> file]];
  AssociationThread[First[table], #] & /@ Rest[table]];
integer[s_] := If[StringStartsQ[s, "-"], -FromDigits[StringDrop[s, 1]], FromDigits[s]];
(* Read the exported decimal, including e-11, without evaluating input. *)
number[""] = absent;
number[s_String] := Module[{parts = StringSplit[s, "e"], digits, shift},
  digits = StringSplit[First[parts], "."];
  shift = If[Length[parts] == 2, integer[Last[parts]], 0] -
    If[Length[digits] == 2, StringLength[Last[digits]], 0];
  integer[StringJoin[digits]] 10^shift];
record[r_] := Module[{v = MapAt[number, r, List /@ (Key /@ numericKeys)]},
  Append[v, "drift" -> If[NumberQ[v["growth"]], v["growth"]/1024, absent]]];
numericKeys = Join[{"n", "i", "ticks", "mu", "first", "period", "initial_width", "still_above"},
  Rest[windowKeys]];

(* A panel never pools confirmed transients and unresolved prefixes.
   The frozen experiment has at most one of these groups per machine and width. *)
panel[raw_] := Module[{all = SortBy[raw, #["i"] &], sample, groups, cycles, stats},
  If[Lookup[all, "i"] =!= Range[0, 31], Throw["Missing or duplicate seed index."]];
  sample = Select[all, #["status"] != "overlap" &];
  groups = DeleteDuplicates[#["status"] & /@ sample];
  If[Length[groups] > 1, Throw["Split the two window populations before comparing."]];
  cycles = GroupBy[Select[all, NumberQ[#["period"]] &], #["period"] &];
  stats = AssociationMap[lower[Lookup[all, #]] &, Keys[metrics]];
  <|"all" -> all, "sample" -> sample, "group" -> If[groups === {}, "overlap", First[groups]],
    "medians" -> stats, "audit8" -> Counts[Lookup[all, "audit8"]],
    "status" -> Counts[Lookup[all, "status"]],
    "cycles" -> KeySort[Map[{Length[#], Length[DeleteDuplicates[Lookup[#, "minimum"]]]} &, cycles]]|>];
load[] := Catch[Module[{raw, groups, required},
  required = {"observations.csv", "seeds.csv", "proofs.json"};
  Do[If[!FileExistsQ[FileNameJoin[{folder, file}]], Throw["Missing " <> file <> " in " <> folder]], {file, required}];
  proofs = Import[FileNameJoin[{folder, "proofs.json"}], "RawJSON"];
  raw = record /@ rows["observations.csv"];
  machines = DeleteDuplicates[Lookup[raw, "machine"]];
  groups = GroupBy[raw, {#["machine"], #["n"]} &];
  seeds = Association[Map[{integer[#["n"]], integer[#["i"]]} -> #["seed_hex"] &, rows["seeds.csv"]]];
  If[Length[machines] != 16 || Sort[machines] =!= Sort[Keys[proofs]] ||
     Sort[Keys[groups]] =!= Sort[Tuples[{machines, widths}]] ||
     Sort[Keys[seeds]] =!= Tuples[{widths, Range[0, 31]}], Throw["Unexpected machines, widths or seeds."]];
  If[!AllTrue[raw, MemberQ[First /@ audits, #["status"]] &&
     (#["status"] == "overlap") == AllTrue[Lookup[#, windowKeys], MissingQ] &],
    Throw["Window measurements disagree with the recorded status."]];
  panels = Map[panel, groups];
  True]];
loaded = Check[load[], "Could not read the comparison files in " <> folder];

ink = RGBColor["#18324B"]; muted = RGBColor["#495F74"]; tint = RGBColor["#EFF4F8"];
colors = RGBColor /@ {"#00716F", "#9F4319"};
label[m_] := Switch[m, "7x/8", "Floor of 7x/8", "3x+1", "Shortcut 3x+1", "3x-1", "Shortcut 3x-1", _, m];
small[x_] := Style[x, 12, muted];
head[x_] := Style[x, 14, Bold, ink];
fmt[x_?MissingQ] := small["\[LongDash]"];
fmt[x_Integer] := x;
fmt[x_?NumberQ] := If[Abs[x] < 1/10000, ScientificForm[N[x], 4], NumberForm[N[x], {7, 4}]];
frac[a_, b_] := Row[{a, " / ", b}];
table[body_] := Grid[body, Alignment -> {Left, Center}, Spacings -> {1.6, .7},
  Background -> {None, {tint, {White, GrayLevel[.98]}}}, BaseStyle -> {13, ink}];
(* The first column is fixed so switching a machine does not move the labels. *)
compare[names_, title_, content_] := table[Prepend[content,
  Join[{Pane[head[title], 243]}, MapThread[Pane[Style[label[#1], 15, Bold, #2], 275] &, {names, colors}]]]];
line[name_, items_, f_] := Prepend[f /@ items, name];
coverage[p_] := Switch[p["group"],
  "before", Row[{frac[Length[p["sample"]], 32], " before entry"}],
  "unresolved", Row[{frac[Length[p["sample"]], 32], " unresolved prefixes"}],
  _, "All 32 touch a cycle"];
value[p_, key_] := Which[
  NumberQ[p["medians"][key]], fmt[p["medians"][key]],
  MemberQ[ratios, key] && p["sample"] =!= {}, small["Undefined (constant steps)"],
  MemberQ[{"mu", "first"}, key], small["No repeat by deadline"],
  True, small["No eligible window"]];
proofLabel[m_] := Switch[proofs[m]["status"], "Open", "Open",
  "Repeats", "All inputs repeat", "Escape", If[m == "29127", "Escape proved from 0", "All inputs escape"]];
overview[names_, pp_] := Column[{
  compare[names, "Seven dimensions", {
    line["Windows used for 1 to 4", pp, coverage],
    line[head["1   Drift"], pp, Row[{value[#, "drift"], If[#["sample"] === {}, "", " bits/tick"]}] &],
    line["Net change in bits", pp, value[#, "growth"] &],
    line[head["2   Peak gain in bits"], pp, value[#, "peak"] &],
    line["First peak, ticks from start", pp, value[#, "first_peak"] &],
    line["Reached +1 / +2 / +4 / +8 bits", pp, Function[p, If[p["sample"] === {}, small["\[LongDash]"],
      Row[Table[Count[Lookup[p["sample"], "peak"], z_ /; z >= t], {t, {1, 2, 4, 8}}], "  /  "]]]],
    line[head["3   Ticks above start"], pp, value[#, "above"] &],
    line["Longest run above start", pp, value[#, "longest"] &],
    line["Still above at the end", pp, If[#["sample"] === {}, small["\[LongDash]"],
      frac[Total[Lookup[#["sample"], "still_above"]], Length[#["sample"]]]] &],
    line[head["4   Cancellation"], pp, small["Variance ratio"] &],
    Sequence @@ Table[line[metrics[k], pp, value[#, k] &], {k, ratios}],
    line[head["5   Cycle entry tick"], pp, value[#, "mu"] &],
    line["First repeat tick", pp, value[#, "first"] &],
    line[head["6   Observed periods"], pp, If[#["cycles"] === {}, small["None observed"], Row[Keys[#["cycles"]], ", "]] &],
    line[head["7   Proof status"], names, proofLabel]}],
  small["Each column uses its own lower medians. Counts refer to seeds. See By seed for matched comparisons."],
  small["Gains use the width at tick n. A lower variance ratio means stronger cancellation relative to rearranged steps."]},
  Spacings -> .7];

(* Compare only matched, confirmed windows for 1-4. Times and periods require
   both repeats, even if one or both cycles began inside the window. *)
eligible[r_, k_] := NumberQ[r[k]] && (!MemberQ[windowKeys, k] || r["status"] == "before");
differences[pp_, k_] := Module[{pairs = Transpose[Lookup[pp, "all"]]},
  (#[[1]][k] - #[[2]][k] &) /@ Select[pairs, AllTrue[#, eligible[#, k] &] &]];
pairedText[pp_, k_] := Module[{d = differences[pp, k], window = MemberQ[windowKeys, k]},
  If[d === {}, Return[small[If[window,
    "No pair has two defined readings confirmed before entry. Unresolved prefixes do not enter the paired counts.",
    "No seed had a detected repeat on both machines by the deadline."]]]];
  Row[{head[frac[Length[d], 32]], If[window, " confirmed pairs", " paired repeats"],
    "      Left lower / equal / higher    ", Style[Row[{Count[d, _?Negative], Count[d, 0], Count[d, _?Positive]}, " / "], Bold],
    "      Median (left minus right)    ", Style[fmt[lower[d]], Bold]}]];
seedPlot[names_, pp_, k_, i_] := Module[{series, valid, lo, hi, pad, marks},
  series = Lookup[#["all"], k] & /@ pp;
  valid = Select[Flatten[series], NumberQ];
  If[valid === {}, Return[Panel[small["No defined values for this measure. See the selected seed below."]]]];
  {lo, hi} = MinMax[valid];
  pad = If[hi > lo, (hi - lo)/10, If[hi == 0, 1, Abs[hi]/10]];
  marks = Table[With[{v = series[[j, s + 1]], x = s + (2 j - 3)/7},
    If[NumberQ[v], {colors[[j]], AbsolutePointSize[If[s == i, 7, 5]],
      Tooltip[Point[{x, v}], Row[{label[names[[j]]], "   seed ", s, "   ", fmt[v]}]]}, {}]],
    {j, 2}, {s, 0, 31}];
  Graphics[{{RGBColor["#E7EDF3"], Rectangle[{i - .48, lo - pad}, {i + .48, hi + pad}]},
    If[lo < 0 < hi, {GrayLevel[.7], Line[{{-1, 0}, {32, 0}}]}, {}], marks},
    Frame -> {{True, False}, {True, False}}, FrameStyle -> muted,
    FrameTicks -> {{Automatic, None}, {Range[0, 31], None}},
    PlotRange -> {{-.7, 31.7}, {lo - pad, hi + pad}}, PlotRangeClipping -> False,
    ImagePadding -> {{85, 14}, {26, 12}}, ImageSize -> {865, 190}, AspectRatio -> Full]];
copyHex[s_String] := If[s == "", small["Unknown"],
  With[{txt = If[StringLength[s] <= 22, s, StringTake[s, 11] <> "..." <> StringTake[s, -7]]},
    Tooltip[Button[txt, CopyToClipboard[s], Appearance -> "Frameless"], "Copy the hexadecimal integer"]]];
reading[r_, k_] := Which[
  NumberQ[r[k]], fmt[r[k]],
  !MemberQ[windowKeys, k], small["No repeat by deadline"],
  r["status"] == "overlap", small["Excluded (cycle overlap)"],
  True, small["Undefined (constant steps)"]];
legend[p_, k_] := Row[{frac[Count[Lookup[p["all"], k], _?NumberQ], 32],
  If[MemberQ[windowKeys, k], Switch[p["group"], "overlap", " shown (cycle overlap)",
    "unresolved", " shown (unresolved)", _, " shown (before entry)"], " detected repeats"]}];
bySeed[names_, pp_, n_, k_, i_] := Module[{rr = #["all"][[i + 1]] & /@ pp},
  Column[{
    Row[{head[metrics[k]], Spacer[24], small["Seed index 0 to 31. The shaded column is selected. Click a hexadecimal value to copy it."]}],
    Row[MapThread[Style[Row[{label[#1], "    ", legend[#2, k]}], 13, Bold, #3] &, {names, pp, colors}], Spacer[28]],
    seedPlot[names, pp, k, i], pairedText[pp, k],
    compare[names, Row[{"Seed ", i, "   ", copyHex[seeds[{n, i}]]}], {
      line[metrics[k], rr, reading[#, k] &],
      line["At 8n / at 16n", rr, Row[{#["audit8"], #["status"]} /. audits, " / "] &],
      line["Initial width at tick n", rr, fmt[#["initial_width"]] &],
      line["Step change and count", rr, If[#["steps"] == "", small["Excluded"], #["steps"]] &],
      line["Above start at end", rr, Switch[#["still_above"], 1, "Yes", 0, "No", _, small["Excluded"]] &],
      line["Entry / first repeat", rr, If[NumberQ[#["mu"]], Row[{#["mu"], #["first"]}, " / "],
        Row[{"No repeat through tick ", 16 n}]] &],
      line["Least period", rr, fmt[#["period"]] &],
      line["Minimum on cycle", rr, copyHex[#["minimum"]] &]}],
    small["The two dots at each index use the same input. Empty positions have no reading. Each difference uses the saved CSV precision."]},
    Spacings -> .65]];

periodCell[p_, period_, color_] := Module[{v = Lookup[p["cycles"], period, {0, 0}]},
  If[p["cycles"] === <||>, Return[small["No repeat seen"]]];
  Row[{Graphics[{{tint, Rectangle[{0, 0}, {32, 1}]}, {color, Rectangle[{0, 0}, {v[[1]], 1}]}},
    PlotRange -> {{0, 32}, {0, 1}}, ImageSize -> {122, 10}, AspectRatio -> Full, ImagePadding -> 0],
    Spacer[12], v[[1]], " seeds, ", v[[2]], If[v[[2]] == 1, " cycle", " cycles"]}]];
recurrence[names_, pp_, n_] := Module[{periods = Union @@ (Keys[#["cycles"]] & /@ pp)},
  Column[{
    compare[names, "5   Time to recurrence", {
      line[Row[{"No repeat by tick ", 8 n}], pp, frac[Lookup[#["audit8"], "unresolved", 0], 32] &],
      line[Row[{"No repeat by tick ", 16 n}], pp, frac[Lookup[#["status"], "unresolved", 0], 32] &],
      line["Confirmed before entry", pp, frac[Lookup[#["status"], "before", 0], 32] &],
      line["Window touches a cycle", pp, frac[Lookup[#["status"], "overlap", 0], 32] &],
      line["Median entry tick", pp, value[#, "mu"] &],
      line["Median first repeat tick", pp, value[#, "first"] &]}],
    small["Medians use detected repeats only, including cycles that overlap the window. Both deadlines audit the same starts."],
    compare[names, "6   Observed cycles", If[periods === {},
      {{"All periods", "No repeat seen", "No repeat seen"}},
      Table[Prepend[MapThread[periodCell[#1, t, #2] &, {pp, colors}], Row[{"Period ", t}]], {t, periods}]]],
    small["Each bar counts seeds out of 32. Within a period, distinct least integers identify distinct cycles."],
    small["The sample can miss cycles. No repeat by the deadline leaves the entry time, period and eventual behavior undetermined."]},
    Spacings -> 1]];

evidence[names_] := Module[{records = proofs /@ names, wrap},
  wrap[s_] := Pane[Style[s, 13, ink], ImageSize -> {350, Automatic}];
  Column[{head["7   Proofs and their limits"],
    table[{
      Prepend[MapThread[Pane[Style[label[#1], 16, Bold, #2], 350] &, {names, colors}], "Machine"],
      line["Status", names, proofLabel], line["Scope", records, wrap[#["outcome"]] &],
      line["Known result", records, wrap[#["method"]] &],
      line["Source", records, Hyperlink[#["evidence"], source[#["source"]]] &],
      line["Ruled out", records, wrap[#["limit"]] &],
      line["Source", records, If[#["limitSource"] == "", small["\[LongDash]"],
        Hyperlink[#["limitEvidence"], source[#["limitSource"]]]] &]}],
    Row[{Hyperlink["Cycle witnesses for the open scanners", source["notes/small-machine-methods.md#L61-L96"]],
      Spacer[32], Hyperlink["Machine definitions", source["orbit-lab/MACHINE-COMPARISONS.md#reference-population"]]}],
    small["These statements come from proofs and counterexamples. They are independent of the selected input width."],
    small["An exclusion applies only to the specified proof family and parameter range. An open question can have many known cycles."]},
    Spacings -> 1]];

show[left_, right_, n_, view_, metric_, seed_] := Module[{names = {left, right}, pp},
  pp = panels[{#, n}] & /@ names;
  Switch[view, 1, overview[names, pp], 2, bySeed[names, pp, n, metric, seed],
    3, recurrence[names, pp, n], 4, evidence[names]]];

TransientExplorer[] := If[loaded =!= True, Style[loaded, Darker[Red]],
  DynamicModule[{left = "1494", right = "3x+1", n = 512, view = 1, metric = "w16", seed = 0},
    Framed[Column[{
      Row[{Style["Left  ", 13, Bold, colors[[1]]], PopupMenu[Dynamic[left], (# -> label[#] &) /@ machines, ImageSize -> 156],
        Spacer[10], Button["Swap", {left, right} = {right, left}], Spacer[10],
        Style["Right  ", 13, Bold, colors[[2]]], PopupMenu[Dynamic[right], (# -> label[#] &) /@ machines, ImageSize -> 156],
        Spacer[28], SetterBar[Dynamic[n], {512 -> "512 bits", 1024 -> "1,024 bits"}]}],
      Row[{SetterBar[Dynamic[view], {1 -> "Overview", 2 -> "By seed", 3 -> "Recurrence & cycles", 4 -> "Proof limits"}],
        Spacer[26], Dynamic[small[Row[{"32 starts   /   ticks ", n, " to ", n + 1024}]], TrackedSymbols :> {n}]}],
      PaneSelector[{2 -> Row[{head["Measure  "], PopupMenu[Dynamic[metric], Normal[metrics], ImageSize -> 225],
        Spacer[32], head["Seed  "], PopupMenu[Dynamic[seed], Range[0, 31]],
        Spacer[10], Button["Previous", seed = Mod[seed - 1, 32]], Button["Next", seed = Mod[seed + 1, 32]]}]},
        Dynamic[view], "", ImageSize -> Automatic],
      Dynamic[show[left, right, n, view, metric, seed], TrackedSymbols :> {left, right, n, view, metric, seed}]},
      Alignment -> Left, Spacings -> .85], FrameStyle -> RGBColor["#D2DDE6"], FrameMargins -> 14,
      Background -> White, BaseStyle -> {FontFamily -> "Helvetica", FontSize -> 13, FontColor -> ink}]]];

End[];
EndPackage[];
