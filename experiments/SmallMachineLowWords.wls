(* Run after SmallMachineLowWords.py --pairs. Supply the CSV path and PNG path. *)
{source, destination} = Take[$ScriptCommandLine, -2];
data = Rest[Import[source, "CSV"]];
groups = GatherBy[data, First];
If[Length[groups] != 6 || !AllTrue[groups, Length[#] == 256 && Total[#[[All, 4]]] == 2048 &],
   Print["Expected six grids with 2048 pairs each."]; Exit[1]];

ink = RGBColor["#182F47"];
muted = RGBColor["#455F75"];
label[s_, p_, size_, color_, weight_:Plain, alignment_:{0,0}] :=
  Text[Style[s, FontFamily -> "Helvetica", FontSize -> size, FontWeight -> weight,
      FontColor -> color], p, alignment];

panel[rows_, index_] := Module[{name, col, x, y, count, scale = 16},
  name = ToString[rows[[1, 1]]];
  col = If[name == "MT", RGBColor["#C45222"], RGBColor["#006E79"]];
  x = 70 + 344 Mod[index, 3];
  y = 418 - 336 Quotient[index, 3];
  count = Count[rows[[All, 4]], _?Positive];
  {label[If[name == "MT", "MT control", name], {x, y + 282}, 21, ink, Bold, {-1,0}],
   label[ToString[count] <> " / 256", {x+256, y + 282}, 16, col, Bold, {1,0}],
   Table[With[{lo = {x, y} + scale r[[2;;3]]},
     {If[Last[r] > 0, col, RGBColor["#E8EEF3"]], Rectangle[lo,lo+scale-1]}], {r,rows}],
   Table[{label[ToString[j], {x + scale j + 7.5, y - 14}, 13, muted],
     label[ToString[j], {x - 16, y + scale j + 7.5}, 13, muted]}, {j,{0,4,8,12,15}}]}
];

plot = Graphics[{
   label["Which four-bit values can follow each other?", {42,791}, 28, ink, Bold, {-1,0}],
   label["Each colored square marks a pair seen at least once in 2,048 pairs of consecutive outputs.",
      {42,753}, 18, muted, Plain, {-1,0}],
   Table[panel[groups[[i+1]],i], {i,0,5}],
   Rotate[label["Next value", {19,377}, 17, muted, Bold], Pi/2],
   label["Current value", {542,30}, 17, muted, Bold]
   }, PlotRange -> {{0,1066},{0,824}}, ImagePadding -> 0, PlotRangePadding -> None,
   ImageSize -> 1066, Background -> White];
UsingFrontEnd[Export[destination, Rasterize[plot, "Image", ImageResolution -> 96], "PNG"]]
