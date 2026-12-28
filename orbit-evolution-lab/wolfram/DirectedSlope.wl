(* Read the saved summary once. Moving the slider never runs a search. *)
BeginPackage["OrbitEvolutionLab`DirectedSlope`"];
DirectedSlopeView::usage = "DirectedSlopeView[] compares reader size and cycle rate along the directed splits for code 1494.";
Begin["`Private`"];
snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
    "experiments", "groupings-slope", "summary.json"}]];
navy = RGBColor["#19364B"];
teal = RGBColor["#006F6D"];
orange = RGBColor["#AD501F"];

validBeamQ[b_] := AssociationQ[b] &&
  MatchQ[Lookup[b, {"attempts","admitted","maxStates","cap"}], {_Integer,_Integer,_Integer,_Integer}] &&
  0 <= b["admitted"] <= b["attempts"] && 0 < b["maxStates"] <= b["cap"] &&
  b["bestRate"] === "1/4";
validQ[d_] := AssociationQ[d] && d["code"] === 1494 &&
  MatchQ[d["cycle"], {__Association}] && Lookup[d["cycle"],"splits"] === Range[0,29] &&
  AllTrue[d["cycle"], Function[r, AllTrue[Lookup[r, {"states","groups","edges","cycleLength"}],
    IntegerQ[#] && # > 0 &]]] &&
  Lookup[d["cycle"],"rate"] === Join[{"1","1"}, ConstantArray["1/4",28]] &&
  IntegerQ[d["nextStates"]] && d["nextStates"] > Last[d["cycle"]]["states"] &&
  MatchQ[d["beams"], {_Association,_Association}] &&
  Sort[Lookup[d["beams"],"policy"]] === {"beam","wide"} && AllTrue[d["beams"], validBeamQ];
readData[file_] := Quiet[Check[With[{d = Import[file,"RawJSON"]},
  If[TrueQ[validQ[d]], d, $Failed]], $Failed]];

statePoints[rows_] := {#["splits"], Log10[N[#["states"]]]} & /@ rows;
ratePoints[rows_] := {#["splits"], #["rate"] /. {"1" -> 1, "1/4" -> 1/4}} & /@ rows;
chart[pts_, s_, label_, color_, ticks_, high_, next_:None] := With[
  {end = If[next === None, Last[pts][[1]], First[next]]},
  Graphics[{
    {color, AbsoluteThickness[2], Line[pts]},
    {navy, Thin, Line[{{s,0},{s,high}}]},
    {color, AbsolutePointSize[8], Point[pts[[s+1]]]},
    If[next === None, {}, {orange, AbsolutePointSize[9], Point[next],
      White, AbsolutePointSize[5], Point[next]}]
    }, Frame -> True, FrameStyle -> navy, FrameLabel -> {"Splits",label},
    FrameTicks -> {{ticks,None},{Append[Range[0,25,5],end],None}},
    GridLines -> {None, First /@ ticks}, GridLinesStyle -> GrayLevel[.91],
    PlotRange -> {{0,end},{0,high}}, PlotRangeClipping -> False,
    ImagePadding -> {{64,18},{47,12}}, ImageSize -> 370, AspectRatio -> .55, Background -> White]];
charts[states_, rates_, next_, s_] := Row[{
  chart[states,s,"Reader states (log scale)",orange,
    Thread[{Range[0,6],{"1","10","100","1k","10k","100k","1M"}}],6.4,next],
  chart[rates,s,"Cycle rate",teal,{{0,"0"},{1/4,"1/4"},{1/2,"1/2"},{3/4,"3/4"},{1,"1"}},1.07]}];
count[n_] := NumberForm[n, DigitBlock -> 3, NumberSeparator -> ","];
details[r_] := Row[{Style["States   ",orange,Bold],count[r["states"]],Spacer[20],
  Style["Rate   ",teal,Bold],r["rate"],Spacer[20],"Groups   ",count[r["groups"]],
  Spacer[20],"Edges   ",count[r["edges"]],Spacer[20],"Cycle length   ",count[r["cycleLength"]]}];
beamTable[beams_] := Grid[Prepend[
  {#["policy"],count[#["attempts"]],count[#["admitted"]],count[#["cap"]],
    count[#["maxStates"]],#["bestRate"]} & /@ SortBy[beams,#["cap"] &],
  Style[#,Bold,navy] & /@ {"Policy","Attempts","Admitted","State cap","Peak states","Best rate"}],
  Alignment -> {{Left,Right,Right,Right,Right,Right}}, Spacings -> {2.5,.7},
  Background -> {None,{GrayLevel[.95]}}];

panel[$Failed] := Style["Check groupings-slope/summary.json for missing or inconsistent results.", Darker[Red]];
panel[d_Association] := With[{rows = d["cycle"], states = statePoints[d["cycle"]],
    rates = ratePoints[d["cycle"]], next = {30,Log10[N[d["nextStates"]]]}},
  DynamicModule[{s = 29}, Column[{
    Style["The cycle rate reaches 1/4 at split 2 and stays there through split 29.", Bold, navy],
    Dynamic[charts[states,rates,next,s], TrackedSymbols :> {s}],
    Row[{"Split   ",Dynamic[Pane[s,30]],Button["−",s = Max[0,s-1]],
      Slider[Dynamic[s],{0,29,1},ImageSize -> 330],Button["+",s = Min[29,s+1]],
      Spacer[12],Button["First 1/4",s = 2],Button["Last measured",s = 29]}],
    Dynamic[details[rows[[s+1]]], TrackedSymbols :> {s}],
    Row[{Style["Open circle   ",orange,Bold],"Split 30 requires ",count[d["nextStates"]],
      " states. Its rate was not measured."}],
    Style["Beam searches",Bold,navy,15],beamTable[d["beams"]]
    }, Spacings -> 1.1]]];
DirectedSlopeView[] := panel[readData[snapshot]];
End[];
EndPackage[];
