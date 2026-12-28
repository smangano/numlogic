(* Inspect recorded reductions offline. All file paths are relative to this package. *)
BeginPackage["OrbitEvolutionLab`GroupingReduction`"];
GroupingReductionView::usage = "GroupingReductionView[] compares current and smallest reader sizes for 16 recorded walks.";
Begin["`Private`"];
snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
    "experiments", "groupings-reduction", "verified", "view.json"}]];
navy = RGBColor["#19364B"];
teal = RGBColor["#006F6D"];
orange = RGBColor["#AD501F"];

validWalkQ[w_] := AssociationQ[w] && IntegerQ[w["seed"]] &&
  MatchQ[w["sizes"], {66, __Integer}] && Length[w["sizes"]] == 251 && Min[w["sizes"]] > 0 &&
  w["best"] === FoldList[Min, w["sizes"]] &&
  MatchQ[w["restarts"], {___Integer}] && SubsetQ[Range[250], w["restarts"]] &&
  MatchQ[w["edits"], {__String}] && Length[w["edits"]] == 250;
validQ[d_] := AssociationQ[d] && Lookup[d, {"code", "reference", "target"}] === {1494,66,27} &&
  ListQ[d["walks"]] && AllTrue[d["walks"], validWalkQ] &&
  Sort[Lookup[d["walks"], "seed"]] === Range[0,15];
readData[file_] := Quiet[Check[With[{d = Import[file,"RawJSON"]},
  If[TrueQ[validQ[d]], d, $Failed]], $Failed]];

record[w_] := First[FirstPosition[w["best"], Last[w["best"]]]] - 1;
points[v_] := Transpose[{Range[0,250], v}];
plot[w_, b_, top_] := Graphics[{
  {GrayLevel[.53], Dashed, Line[{{0,27},{250,27}}]},
  {orange, AbsoluteThickness[1.4], Line[points[w["sizes"]]]},
  {teal, AbsoluteThickness[2.4], Line[points[w["best"]]]},
  {navy, AbsoluteThickness[1], Line[{{b,0},{b,top}}]},
  {orange, AbsolutePointSize[10], Point[{b, w["sizes"][[b+1]]}]},
  {teal, AbsolutePointSize[6], Point[{b, w["best"][[b+1]]}]}
  }, Frame -> True, FrameStyle -> navy, FrameLabel -> {"Batch", "Reader states"},
  PlotRange -> {{0,250},{0,top}}, PlotRangeClipping -> False, ImagePadding -> {{55,22},{48,12}},
  GridLines -> {None, Range[10,top,10]}, GridLinesStyle -> GrayLevel[.91],
  AspectRatio -> .35, ImageSize -> 740, Background -> White];
details[w_, b_] := Column[{
  Row[{Style["Current   ", orange, Bold], w["sizes"][[b+1]], Spacer[25],
       Style["Best so far   ", teal, Bold], w["best"][[b+1]], Spacer[25],
       Style["Dashed line   27", GrayLevel[.35]], Spacer[25],
       "Restarts so far   ", Count[w["restarts"], n_ /; n <= b]}],
  Row[{Style[Which[b == 0, "Start", MemberQ[w["restarts"],b], "Restart", True, "Edit"], Bold, navy],
       Spacer[12], If[b == 0, "Initial 66-state reader", w["edits"][[b]]]}]
  }, Spacings -> .6];
panel[$Failed] := Style["Check groupings-reduction/verified/view.json for missing or inconsistent results.", Darker[Red]];
panel[d_Association] := With[{ws = SortBy[d["walks"], #["seed"] &],
    top = 10 Ceiling[(Max[Lookup[d["walks"], "sizes"]] + 1)/10]},
  DynamicModule[{seed = 13, b = 46},
    Column[{
      Row[{Style["Seed   ",Bold,navy], SetterBar[Dynamic[seed], Range[0,15]]}],
      Dynamic[With[{w = ws[[seed+1]]}, Row[{Style["Smallest in this walk   ",Bold,navy],
        Last[w["best"]], " states, first reached at batch ", record[w]}]], TrackedSymbols :> {seed}],
      Dynamic[plot[ws[[seed+1]],b,top], TrackedSymbols :> {seed,b}],
      Row[{"Batch  ", Dynamic[Pane[b,35]], Button["−", b = Max[0,b-1]],
        Slider[Dynamic[b],{0,250,1},ImageSize -> 370], Button["+", b = Min[250,b+1]],
        Spacer[12], Button["First minimum", b = record[ws[[seed+1]]]]}],
      Dynamic[details[ws[[seed+1]],b], TrackedSymbols :> {seed,b}]
      }, Spacings -> 1.1]]];
GroupingReductionView[] := panel[readData[snapshot]];
End[];
EndPackage[];
