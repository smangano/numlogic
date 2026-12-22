(* Run SmallMachineGrowerParity.py --lags first. Supply CSV and PNG paths. *)
{source, destination} = Take[$ScriptCommandLine, -2];
rows = Rest[Import[source, "CSV"]];
sets = GatherBy[rows, First];
If[Length[sets] != 6 || !AllTrue[sets, #[[All, 2]] == Range[128] &],
   Print["Expected six lag profiles."]; Exit[1]];

(* Independent check of the two-sided tails with numerical binomial CDFs. *)
error[{_, d_, n_, x_, p_}] := Abs[p - Min[1., 2 CDF[BinomialDistribution[n, .5], Min[x,n-x]]]];
err = Max[error /@ rows];
Print["Maximum difference in lag p-values ", err];
If[!TrueQ[err < 10^-8], Exit[1]];

ink = RGBColor["#162B44"];
muted = RGBColor["#486175"];
mark = RGBColor["#B74811"];
teal = RGBColor["#10787B"];
cut = .05 / 690;
label[str_, pos_, size_, color_, weight_:Plain, anchor_:{0,0}] :=
  Text[Style[str, FontFamily -> "Helvetica", FontSize -> size,
    FontWeight -> weight, FontColor -> color], pos, anchor];
pos[d_] := 136 + 6.5 (d - 1);
panel[data_, j_] := Module[{base = 572 - 100 j, name = ToString[data[[1,1]]], y},
  y[p_] := base - 17 Log10[p];
  {label[If[name == "MT", "MT control", name], {113,base+30}, 16, ink, Bold, {1,0}],
   {RGBColor["#E0E7EB"], Rectangle[{130,base}, {968,base+0.8}]},
   {RGBColor["#D9A997"], AbsoluteDashing[{3,3}], Line[{{130,y[.01]}, {968,y[.01]}}]},
   {RGBColor["#813147"], Line[{{130,y[cut]}, {968,y[cut]}}]},
   Table[With[{u=pos[r[[2]]], p=r[[5]]},
     {If[p<.01,mark,teal], Rectangle[{u-2,base},{u+2,y[p]}]}], {r,data}],
   If[j == 0, {label["0.01", {978,y[.01]},13,mark,Plain,{-1,0}],
      label["0.000072", {978,y[cut]},13,RGBColor["#813147"],Plain,{-1,0}]}, {}]}
];
chart = Graphics[{
  label["Does parity repeat or alternate at a fixed spacing?", {37,736},25,ink,Bold,{-1,0}],
  label["Taller bars mean smaller p-values. Orange flags a single test at 1%.", {37,697},17,muted,Plain,{-1,0}],
  label["No bar reaches the solid line for the full set of 690 comparisons.", {37,672},17,muted,Plain,{-1,0}],
  Table[panel[sets[[i+1]],i],{i,0,5}],
  Table[label[ToString[d],{pos[d],52},14,muted],{d,{1,16,32,48,64,80,96,112,128}}],
  label["Spacing between observations (ticks)", {547,21},16,ink,Bold]
}, PlotRange->{{0,1078},{0,770}},ImagePadding->0,PlotRangePadding->None,ImageSize->1078,Background->White];
UsingFrontEnd[Export[destination,Rasterize[chart,"Image",ImageResolution->96],"PNG"]]
