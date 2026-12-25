(* Open notebooks/TransientComparison.nb or use Get on this file. *)
Module[{dir, file, data, byKey, delta, rows, sizes, label, x, y, ink, colors, dots, w},
  (* Get sets $InputFileName. Evaluating the open source cell uses its
     notebook directory instead. Never change the user's working directory. *)
  dir = Which[
    StringQ[$InputFileName] && $InputFileName =!= "",
      DirectoryName[ExpandFileName[$InputFileName]],
    $FrontEnd =!= Null, Quiet[Check[NotebookDirectory[], $Failed]],
    True, $Failed];
  If[!StringQ[dir],
    Print["Open notebooks/TransientComparison.nb in the numlogic checkout or use Get with the full path to experiments/TransientComparison.wl."];
    Return[$Failed]];
  file = ExpandFileName[FileNameJoin[{dir, "..", "results", "transients", "observations.csv"}]];
  If[!FileExistsQ[file],
    Print["Missing comparison data at ", file, ". Keep notebooks, experiments and results in the same checkout."];
    Return[$Failed]];
  data = Import[file, "CSV"];
  If[!ListQ[data] || Length[data] < 2 || !MatchQ[First[data], {"machine","n","i",___}] ||
      !AllTrue[{"status","w2","w16","u2","u16"}, MemberQ[First[data], #] &],
    Print["Expected the transient comparison table in ", file, "."];
    Return[$Failed]];
  byKey = Association[Map[Function[r, {ToString[r[[1]]], r[[2]], r[[3]]} ->
      AssociationThread[First[data], r]], Rest[data]]];
  delta[n_, i_, key_] := Module[{a, b},
    {a, b} = byKey[{#, n, i}] & /@ {"1494", "3x+1"};
    If[!AllTrue[{a, b}, AssociationQ[#] && #["status"] == "before" &],
      Return[Missing["Unverified"]]];
    a[key] - b[key]];
  sizes = {512, 1024};
  rows = {"w2", "w16", "u2", "u16"};
  label = {"Bit length, 2 ticks", "Bit length, 16 ticks",
    "Interpolated, 2 ticks", "Interpolated, 16 ticks"};
  ink = RGBColor["#162F47"];
  colors = RGBColor /@ {"#007D7F", "#9A471D"};
  x[v_] := 198 + (v + 1.2) 520;
  y[j_] := 375 - 87 (j - 1);
  w = Table[Table[delta[n, i, key], {i, 0, 31}], {key, rows}, {n, sizes}];
  If[Dimensions[w] =!= {4, 2, 32} || !ArrayQ[w, 3, NumericQ] ||
     Min[w] < -1.2 || Max[w] > 0.2,
    Print["Expected 32 confirmed pairs per width in the plot range. Check ", file, "."];
    Return[$Failed]];
  dots[j_, k_] := Module[{v = w[[j,k]], z = y[j] + If[k == 1, 14, -14]},
    {colors[[k]], Text[Style[ToString[sizes[[k]]], 13], {174,z}, {1,0}],
     Opacity[0.65], Table[Disk[{x[v[[i]]], z + Mod[7 i, 17] - 8}, 3.45], {i,32}],
     Opacity[1], Text[Style[ToString[Count[v, _?Negative]] <> "/32", 14, Bold],
       {982,z}]}];
  Graphics[{
    ink, Text[Style["Variance ratio difference   /   1494 minus shortcut Collatz", 23, Bold],
      {16, 492}, {-1,0}],
    Text[Style["Each dot is a paired seed. Left of zero means stronger cancellation on 1494.", 15],
      {16, 460}, {-1,0}],
    Text[Style["Bits", 12, Bold], {174,426}, {1,0}],
    Text[Style["Lower", 12, Bold], {982,426}],
    Table[{If[t == 0, ink, GrayLevel[.86]], AbsoluteThickness[If[t == 0,1.5,.75]],
      Line[{{x[t],78},{x[t],409}}], ink,
      Text[Style[If[t == 0, "0", ToString[NumberForm[N[t],{2,1}]]], 13],
       {x[t],55} ]}, {t,-6/5,1/5,1/5}],
    Table[{ink, Text[Style[label[[j]],13,Bold], {10,y[j]}, {-1,0}],
      dots[j,1],dots[j,2]}, {j,4}],
    Text[Style["1,024 ticks per window   /   Each width has 32 paired, confirmed pre-cycle windows.", 13],
         {16,19},{-1,0}]},
    PlotRange -> {{0,1024},{0,520}}, ImageSize -> 1024,
    BaseStyle -> {FontFamily -> "Helvetica"}, Background -> White]
]
