(* Compare paired searches from the saved summary, without reading proposals. *)
BeginPackage["OrbitEvolutionLab`MatchedGrouping`"];
MatchedGroupingView::usage = "MatchedGroupingView[] compares two structural archives and the direct construction on 1494.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
    "experiments", "groupings-matched", "summary.json"}]];
seeds = Range[8, 23];
arms = {"score", "coin"};
labels = {"Score only", "Coin only", "Both", "Neither"};
metrics = {"first" -> "First hit", "smallest" -> "Smallest reader", "tested" -> "Eligible",
           "admitted" -> "Admitted", "cells" -> "Occupied cells"};
navy = RGBColor["#19364B"];
teal = RGBColor["#006F6D"];
orange = RGBColor["#AD501F"];

validRunQ[r_] := AssociationQ[r] &&
  MatchQ[Lookup[r, {"seed", "arm", "admitted", "tested", "cells"}],
    {_Integer, "score" | "coin", _Integer, _Integer, _Integer}] &&
  0 <= r["tested"] <= r["admitted"] <= 20000 && 0 <= r["cells"] <= r["admitted"] &&
  ((r["first"] === Null && r["smallest"] === Null) ||
    (IntegerQ[r["first"]] && IntegerQ[r["smallest"]] && r["tested"] > 0 &&
      1 <= r["first"] <= 20000 && 1 <= r["smallest"] <= 64));

(* Each pair always lists Score before Coin. Each seed contributes once. *)
pairRows[runs_] := Table[
  Table[SelectFirst[runs, #["seed"] == seed && #["arm"] == arm &], {arm, arms}], {seed, seeds}];
category[pair_] := Switch[IntegerQ /@ Lookup[pair, "first"],
  {True, False}, 1, {False, True}, 2, {True, True}, 3, {False, False}, 4];
tally[pairs_] := With[{k = category /@ pairs}, Table[Count[k, i], {i, 4}]];
tail[a_, b_] := Total[Binomial[a + b, Range[a, a + b]]]/2^(a + b);
validPairsQ[p_, pairs_] := With[{v = tally[pairs]},
  AssociationQ[p] && Lookup[p, {"score_only", "coin_only", "both", "neither"}] === v &&
  MatchQ[Lookup[p, {"p_num", "p_den"}], {_Integer, _Integer}] && p["p_den"] > 0 &&
  p["p_num"]/p["p_den"] === tail[v[[1]], v[[2]]]];
validQ[d_] := AssociationQ[d] &&
  Lookup[d, {"code", "budget", "cap", "word"}] === {1494, 20000, 64, {1, -2, -2, 1, 1, 1}} &&
  AssociationQ[d["direct"]] && IntegerQ[d["direct"]["states"]] && d["direct"]["states"] > 0 &&
  ListQ[d["runs"]] && AllTrue[d["runs"], validRunQ] &&
  Sort[Lookup[#, {"seed","arm"}] & /@ d["runs"]] === Sort[Tuples[{seeds, arms}]] &&
  validPairsQ[d["paired"], pairRows[d["runs"]]];
readData[file_] := Quiet[Check[With[{d = Import[file, "RawJSON"]},
  If[TrueQ[validQ[d]], d, $Failed]], $Failed]];

table[headers_, rows_] := Grid[Prepend[rows, Style[#, Bold, navy] & /@ headers],
  Alignment -> {{Left, {Right}}, Center}, Spacings -> {1.3, .38},
  Dividers -> {None, {False, True}}, Background -> {None, {White, {RGBColor["#F1F6FA"], White}}}];
verdict[p_] := If[p <= 1/20, "Evidence favoring score", "Inconclusive for a score advantage"];
relative[n_] := Which[n < 29, Row[{29 - n, " fewer"}], n > 29, Row[{n - 29, " more"}], True, "same size"];
summary[pairs_, direct_] := Module[{a,b,c,e,p},
  {a,b,c,e} = tally[pairs];
  p = tail[a,b];
  Column[{
    table[Join[{"Score hits", "Coin hits"}, labels],
      {{Row[{a+c," / 16"}], Row[{b+c," / 16"}], a,b,c,e}}],
    Row[{Style[verdict[p], Bold, navy], Spacer[18], "Exact one-sided p = ", p,
      Spacer[18], "Pairs with one hit only   ", a+b}],
    Row[{"Smallest direct reader found   ", Style[direct, Bold, navy], " states   (",
      relative[direct], " compared with the earlier 29)"}]
  }, Spacings -> .75]];

(* The position of each marker uses the same scale in each row. *)
display[n_] := If[n === Null, "—", n];
markers[vals_, limit_] := Graphics[{
    {GrayLevel[.83], Line[{{0, 0}, {1, 0}}]},
    MapThread[If[IntegerQ[#1], {#2, AbsolutePointSize[6], Point[{#1/limit, #3}]}, {}] &,
      {vals, {teal, orange}, {.017, -.017}}]},
    PlotRange -> {{0, 1}, {-.04, .04}}, PlotRangeClipping -> False,
    ImagePadding -> {{5,5},{2,2}}, ImageSize -> {200,20}];
comparison[pairs_, metric_, only_] := Module[{show, limit, rows},
  show = If[TrueQ[only], Select[pairs, category[#] <= 2 &], pairs];
  If[show === {}, Return[Style["No seed has a hit in just one arm.", Italic, navy]]];
  limit = If[metric === "smallest", 64, 20000];
  rows = Table[With[{vals = Lookup[pair, metric], k = category[pair]},
    {First[pair]["seed"], Style[display[vals[[1]]], Bold, teal],
     Style[display[vals[[2]]], Bold, orange], markers[vals,limit], labels[[k]]}], {pair, show}];
  table[{"Seed", "Score", "Coin", Row[{metric /. metrics, "   (0 to ", limit, ")"}], "Who hit?"}, rows]];

panel[$Failed] := Style["Missing or inconsistent data in groupings-matched/summary.json.", Darker[Red]];
panel[d_Association] := With[{pairs = pairRows[d["runs"]], direct = d["direct"]["states"]},
  DynamicModule[{metric = "first", only = False},
    Column[{
      summary[pairs, direct],
      Row[{SetterBar[Dynamic[metric], metrics], Spacer[15], Checkbox[Dynamic[only]], "  One arm only"}],
      Dynamic[comparison[pairs, metric, only], TrackedSymbols :> {metric, only}]
    }, Spacings -> 1.1]]];
MatchedGroupingView[] := panel[readData[snapshot]];
End[];
EndPackage[];
