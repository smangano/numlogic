(* Independent replay of the small rows of CollatzSecondBlock.csv.
   Use the full exponents for grouping and evaluate every shortcut directly.
   Only the low 2 k bits of each crest are needed for its 2 k parities. *)

energy[values_] := Total[Values[Counts[values]]^2];

checkRow[family_, k_] := Module[
  {size = 2^k, inputs, exponents, powers, x, bit, first, second, bins,
   collisions, aligned, raw},
  inputs = Range[size, 2 size - 1];
  exponents = If[family === "ordinary", inputs, 1 + 2 3^inputs];
  powers = PowerMod[3, #, size^2] & /@ exponents;
  raw = Quotient[powers, size];
  x = powers - 1;
  first = second = 0;
  Do[
    bit = Mod[x, 2];
    If[i <= k, first += bit, second += bit];
    x = Quotient[(1 + 2 bit) x + bit, 2];
    If[i == k, bins = Mod[x, size]],
    {i, 2 k}
  ];
  collisions = energy[bins];
  aligned = energy[Transpose[{exponents + first, bins}]];
  {family, k, size, collisions, aligned, collisions - aligned,
   Length[Union[bins]], Max[Values[Counts[bins]]], energy[raw],
   Total[second], Count[second, s_ /; 20 s > 11 k]}
];

file = FileNameJoin[{DirectoryName[$InputFileName], "CollatzSecondBlock.csv"}];
(* This numeric CSV contains no quoting or embedded commas. *)
fields = StringSplit[#, ","] & /@ Rest[ReadList[file, Record]];
rows = Prepend[FromDigits /@ Rest[#], First[#]] & /@ fields;
checked = 0;
Do[
  expected = Select[rows, #[[1]] == family && #[[2]] == k &];
  actual = checkRow[family, k];
  If[expected =!= {actual},
    Print["Mismatch at ", {family, k}, ". CSV ", expected, ". Replay ", actual];
    Exit[1]
  ];
  checked++,
  {k, 1, 12}, {family, {"ordinary", "hard"}}
];
WriteString["stdout", "Verified all columns of ", ToString[checked], " rows.\n"];
