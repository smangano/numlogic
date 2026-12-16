(* Computations and views embedded by build-ranking-notebook.wls.
   All transition, comparison and cut calculations use exact integers. *)

width[n_] := IntegerLength[n, 2]
bits[n_] := IntegerString[n, 2]
tick[n_] := If[EvenQ[n], n/2, (3 n + 1)/2]
minus[n_] := If[EvenQ[n], n/2, (3 n - 1)/2]

(* Each record lists the input, old carry, emitted digit and new carry.
   Both scanners see two final zeros so their columns stay aligned. *)
scan[n_, alt_] := Module[{a = 2, digits = Rest[Reverse[IntegerDigits[n, 2]]]},
  Table[With[{old = a},
    a = If[alt, If[b == 1, 2, Max[0, old - 1]], Quotient[old + 3 b, 2]];
    {b, old, Mod[old + b, 2], a}], {b, Join[digits, {0, 0}]}]]

readout[rows_] := FromDigits[Reverse[rows[[All, 3]]], 2]
other[n_] := If[EvenQ[n], n/2, readout[scan[n, True]]]

key[n_] := Module[{pos, parity, opp, z},
  pos = Flatten[Position[Reverse[IntegerDigits[n, 2]], 1]] - 1;
  parity = Mod[Last[pos], 2];
  opp = Select[pos, Mod[#, 2] != parity &];
  If[opp =!= {},
    {1, SelectFirst[pos, # > Last[opp] &], 0, 0},
    z = Quotient[pos, 2];
    {0, Last[z] + 1, If[First[z] == 0 && Length[z] > 1, z[[2]], 0], parity}]]

lower[a_, b_] := a =!= b && OrderedQ[{a, b}]
step[map_] := Switch[map, "T", tick, "U", other, "S", minus]
score[rule_, n_] := Switch[rule,
  "Number", n, "Width", width[n], "Key", key[n], "Parity", Mod[n, 2]]

(* The central test compares every later term with the SAME seed. *)
trial[x_, map_, rule_, r_, cutoff_] := Module[{path, scores, drops, small},
  path = NestList[step[map], x, r];
  scores = score[rule, #] & /@ path;
  drops = lower[#, First[scores]] & /@ Rest[scores];
  small = (# <= cutoff &) /@ path;
  {path, drops, small, !MemberQ[Join[drops, small], True]}]

(* A suffix of three equal columns.  The user supplies the entire
   transition map on this letter, including non-injective cases. *)
walk[mode_, start_, k_] := NestList[Switch[mode,
  "Swap", 1 - #, "Stay", #, "To A", 0, "To B", 1] &, start, k]

pump[low_, k_] := If[low, 2^(15 + k) - 1665, (31103 + 1) 2^k - 1]

lift[sign_, h_, w_, c_, t_] := Module[{m, s, g, x, path},
  m = NestList[minus, c, w];
  s = Prepend[Accumulate[Mod[Most[m], 2]], 0];
  g = 3^s/2^Range[0, w];
  x = h 2^w + sign c;
  path = NestList[If[sign == -1, tick, minus], x, w];
  {path, m, s, g, 3^s[[t + 1]] h 2^(w - t) + sign m[[t + 1]],
    Total[Take[1/g, t]], (4 m[[t + 1]] - 1)/g[[t + 1]]}]

(* All cuts are strictly interior. A high cut after j columns leaves
   width(n)-j low bits. The numeric reader sees only the scanned prefix. *)
suffix[n_, j_, low_] := If[low, j, width[n] - j]
seen[n_, j_, low_] := If[low, Mod[n, 2^j], Quotient[n, 2^(width[n] - j)]]
cutValue[u_, v_, j_, low_] := With[{p = suffix[u, j, low], h = suffix[v, j, low]},
  2^(1 + h - p) Quotient[v, 2^h] - (1 + 2 Mod[u, 2]) Quotient[u, 2^p]]

record[path_, j_, low_] := {
  (cutValue[#[[1]], #[[2]], j, low] & /@ Partition[path, 2, 1]),
  (Sign[seen[#, j, low] - seen[First[path], j, low]] & /@ Rest[path])}

splice[n_, i_, j_, low_] := With[{p = Min[suffix[n, i, low], suffix[n, j, low]]},
  Quotient[n, 2^(p + j - i)] 2^p + Mod[n, 2^p]]

exposed[n_, w_, low_] := With[{k = width[n] - w},
  If[k <= 0, "", If[low, StringTake[bits[n], k], StringTake[bits[n], -k]]]]
hasRun[str_, q_] := StringContainsQ[str, StringRepeat["1", q]]

(* A small shared visual vocabulary. All binary words are printed MSB left
   except in the explicitly labeled carry trace. *)
ink = RGBColor[.095, .19, .25]
sea = RGBColor[0, .34, .36]
clay = RGBColor[.65, .23, .09]
dim = RGBColor[.29, .37, .42]
pale = RGBColor[.933, .953, .957]
mint = RGBColor[.82, .94, .91]
sand = RGBColor[1, .904, .82]

txt[s_, col_:ink, size_:13] := Style[s, FontFamily -> "Helvetica", FontSize -> size, FontColor -> col]
bold[s_, col_:ink, size_:14] := Style[txt[s, col, size], Bold]
mono[s_, col_:ink, size_:14] := Style[s, FontFamily -> "Menlo", FontSize -> size, FontColor -> col]
label[s_] := bold[s, dim, 11]
mark[b_, yes_, no_] := If[b, bold[yes, sea, 13], bold[no, clay, 13]]
line[items_] := Row[items, Spacer[8]]
stack[items_] := Column[items, Alignment -> Left, Spacings -> .82]
table[rows_] := Grid[rows, Alignment -> {{Left, {Center}}, Center},
  Spacings -> {1.05, .62}, Background -> {None, {pale, {White, Lighter[pale, .52]}}}]
pad[k_] := StringJoin[ConstantArray["-", k]]
joinDigits[a_, b_, c_, size_:15] := Row[{mono[a, ink, size],
  Style[mono[b, clay, size], Background -> sand, Bold], mono[c, ink, size]}]
decimal[x_] := NumberForm[N[x], {10, 4}, NumberPadding -> {"", "0"}, ExponentFunction -> (Null &)]

carryView[n_] := Module[{a, b, hits, row, idx, out},
  out = line[{label["INPUT"], mono[bits[n]], txt[n], Spacer[12],
    label["T"], bold[tick[n], clay, 18], mono[bits[tick[n]], clay],
    Spacer[12], label["U"], bold[other[n], sea, 18], mono[bits[other[n]], sea]}];
  If[EvenQ[n], Return[stack[{out, txt["Even input. Both machines drop the final 0 and copy all other bits."],
    line[{mono[bits[n]], txt["\[RightArrow]"], mono[bits[n/2], sea]}]}]]];
  a = scan[n, False]; b = scan[n, True];
  hits = Flatten[Position[a[[All, {1, 2}]], {1, 0}]];
  idx = Range[Length[a]];
  row[title_, values_, color_] := Prepend[MapThread[
    Item[mono[#1, color, 14], Background -> If[MemberQ[hits, #2], sand, White]] &,
    {values, idx}], bold[title, color, 12]];
  stack[{out,
    txt["Scan order  \[RightArrow]     Drop the units 1. Start at carry 2. The last two inputs are padding zeros.", dim, 12],
    table[{Prepend[Map[label, Join[Range[width[n] - 1], {"pad", "pad"}]], label["Bit position"]],
      row["Read", a[[All, 1]], ink], row["T   carry in", a[[All, 2]], clay],
      row["T   write", a[[All, 3]], clay], row["T   carry out", a[[All, 4]], clay],
      row["U   carry in", b[[All, 2]], sea], row["U   write", b[[All, 3]], sea],
      row["U   carry out", b[[All, 4]], sea]}],
    If[hits === {}, txt["No changed transition on this input. Both outputs agree.", dim],
      txt["Peach marks T reading 1 at carry 0. The carries split at the first such column. The output changes later.", clay, 12]]}]]

(* In an orbit plot the vertical coordinate is log base two. Grid labels
   give actual values and the tooltips retain the exact integers. *)
orbitPlot[path_, flags_, focus_, cutoff_] := Module[{r, hi, levels, points, stride, y},
  r = Length[path] - 1;
  hi = Max[2, width[Max[Max[path], cutoff]]];
  levels = Range[0, hi, Ceiling[hi/4]];
  stride = Max[1, Ceiling[r/8]];
  y = N[Log[2, path]];
  points = Transpose[{Range[0, r], y}];
  Graphics[{
    {pale, AbsoluteThickness[1], Table[Line[{{0, i}, {r, i}}], {i, levels}]},
    If[cutoff > 0, {clay, Dashed, Line[{{0, Log[2, cutoff]}, {r, Log[2, cutoff]}}]}, {}],
    {dim, AbsoluteThickness[1.25], Line[points]},
    Table[Tooltip[{If[flags[[i + 1]], sea, clay], AbsolutePointSize[If[r > 56, 4, 6]],
      Point[points[[i + 1]]]}, Row[{"Tick ", i, "    ", path[[i + 1]]}]], {i, 0, r}],
    If[focus >= 0, {ink, AbsoluteThickness[1.5], Line[{{focus, 0}, {focus, hi}}],
      AbsolutePointSize[10], Point[points[[focus + 1]]]}, {}]},
    AspectRatio -> .235, ImageSize -> 604, ImagePadding -> {{64, 14}, {31, 10}},
    PlotRange -> {{0, r}, {-.2, hi + .25}}, PlotRangeClipping -> False,
    Frame -> {{True, False}, {True, False}}, FrameStyle -> dim,
    FrameTicks -> {{({#, ToString[2^#]} & /@ levels), None}, {Range[0, r, stride], None}},
    FrameLabel -> {txt["shortcut tick", dim, 11], None}, LabelStyle -> {FontSize -> 10, FontColor -> ink},
    Background -> White]]

rankView[seed_, map_, t_] := Module[{path, j, a, b, ka, kb, shown, row, coord, pos},
  path = NestWhileList[step[map], seed, # != 1 &, 1, 25];
  j = Min[t, Length[path] - 2];
  {a, b} = path[[{j + 1, j + 2}]];
  {ka, kb} = key /@ {a, b};
  coord = SelectFirst[Range[4], ka[[#]] != kb[[#]] &, 0];
  pos[n_] := Flatten[Position[Reverse[IntegerDigits[n, 2]], 1]] - 1;
  row[n_, k_] := {bold[n], mono[bits[n]], mono[Row[pos[n], ", "], dim, 12],
    If[First[k] == 0, bold["Sparse", sea, 12], bold["Mixed", clay, 12]],
    mono[Row[Table[If[i == coord, Style[k[[i]], Bold, Background -> sand], k[[i]]],
      {i, 4}], "   "], ink, 15]};
  shown = line[{label["TICK"], bold[j], txt["\[RightArrow]"], bold[j + 1],
    Spacer[12], mark[lower[kb, ka], "Key drops", "No key drop"],
    txt[If[coord == 0, "Equal keys", "First difference in coordinate " <> ToString[coord]], dim, 12]}];
  stack[{shown, table[{label /@ {"Value", "Binary", "Ones at", "Block", "Key"}, row[a, ka], row[b, kb]}],
    orbitPlot[path, (First[key[#]] == 0 &) /@ path, j, 0],
    txt["The black dot selects the current value. Teal means sparse and rust means mixed. Stop at 1 or 25 ticks.", dim, 12]}]]

waitView[x_, map_, rule_, r_, cutoff_] := Module[{path, drops, small, fail, first, stop, count},
  {path, drops, small, fail} = trial[x, map, rule, r, cutoff];
  first = FirstPosition[drops, True, {}]; stop = FirstPosition[small, True, {}];
  count = Count[Differences[path], _?Negative];
  stack[{Which[fail, bold["Failure through tick " <> ToString[r] <> "   \[CenterDot]   All terms exceed B and no rank falls below the seed.", clay, 13],
      stop =!= {} && (first === {} || First[stop] - 1 <= First[first]),
        bold["The orbit reaches the cutoff. This segment cannot witness a failure.", sea, 13],
      True, bold["A later term ranks below the seed within the selected time.", sea, 13]],
    table[{label /@ {"Seed", "First rank drop", "First value \[LessEqual] B", "Local numerical drops"},
      {mono[x], mono[If[first === {}, "none", First[first]]],
       mono[If[stop === {}, "none", First[stop] - 1]], mono[count]}}],
    orbitPlot[path, Prepend[drops, False], -1, cutoff],
    txt["Teal dots rank below the seed. Rust dots do not. The dashed line marks B. Hover for exact values.", dim, 12]}]]


(* Repeat two columns at a time, so either possible loop length divides
   the increment. The alignment determines which end receives the ones. *)
pumpView[low_, mode_, start_, times_] := Module[
  {k = 2 times, y, states, word, a, b, fmt, path, result, end},
  y = pump[low, k];
  states = walk[mode, start, 3 + k];
  fmt[v_] := If[v == 0, "A", "B"];
  word[str_, count_] := If[low, joinDigits["", StringTake[str, count], StringDrop[str, count]],
    joinDigits[StringDrop[str, -count], StringTake[str, -count], ""]];
  a = If[low, pad[3 + k] <> bits[4095], bits[4095] <> pad[3 + k]];
  b = If[low, pad[k] <> bits[31103], bits[31103] <> pad[k]];
  path = NestList[tick, 4095, 101];
  result = MemberQ[path, y];
  end = Nest[tick, y, 5];
  stack[{table[{label /@ {"Track", "Binary words", "Value"},
      {txt["Fixed seed"], mono[a, dim, 15], mono[4095]},
      {txt["Tick 5"], If[low, Row[{mono[pad[k], dim, 15], word[bits[31103], 3]}],
        Row[{word[bits[31103], 3], mono[pad[k], dim, 15]}]], mono[31103]},
      {txt["Extended"], word[bits[y], 3 + k], mono[y, clay]}}],
    txt["State before the three highlighted columns, then after each one. The bar marks the original end.", dim, 12],
    line[{mono[Row[fmt /@ Take[states, 4], " \[RightArrow] "], sea],
      mono["|", dim], mono[Row[fmt /@ Drop[states, 4], " \[RightArrow] "], clay, 13]}],
    line[{mark[states[[4]] == Last[states], "Same final state", "Different final state"],
      mark[result, "On the orbit of 4095", "Absent from the orbit of 4095"]}],
    line[{label["GAP TO NEXT POWER OF TWO"], mono[2^width[y] - y],
      Spacer[12], label["FIVE TICKS FROM EXTENDED VALUE"], mono[end]}]}]]

(* A strip aligns the actual input parities. The last column is the
   parity of the endpoint, not another tick covered by the lift. *)
parityStrip[path_, t_] := Row[MapIndexed[Function[{n, ix},
  With[{j = First[ix] - 1}, Tooltip[
    Framed[mono[If[OddQ[n], "1", "0"], If[j == t, White, ink], 12],
      FrameStyle -> White, FrameMargins -> {{4, 4}, {3, 3}},
      Background -> Which[j == t, sea, j == Length[path] - 1, sand, True, pale]],
    Row[{"Tick ", j, "    ", n}]]]], path]]

liftView[sign_, h_, w_, c_, time_] := Module[
  {t = Min[time, w], path, m, s, g, expected, spent, left, ceiling, y, name, reference, k, stripped},
  {path, m, s, g, expected, spent, left} = lift[sign, h, w, c, t];
  ceiling = 4 c - 1; y = path[[t + 1]];
  name = If[sign == -1, "T", "S"]; reference = If[sign == -1, -m, m];
  k = Max[0, width[y] - width[First[path]]]; stripped = bits[y];
  stack[{line[{label["SEED"], bold[First[path]], label["TICK"], bold[t],
    label["ODD INPUTS SO FAR"], bold[s[[t + 1]]], label["CURRENT VALUE"], bold[y, sea]}],
    Grid[{{bold[name <> " on seed", ink, 12], parityStrip[path, t]},
      {bold[If[sign == -1, "T on \[Minus]c", "S on c"], dim, 12], parityStrip[reference, t]}},
      Alignment -> Left, Spacings -> {.8, .18}],
    txt["Read parity from left to right. The selected tick is teal. At W the endpoint parities differ.", dim, 12],
    line[{mono[Row[{3, "^", s[[t + 1]], " \[Times] ", h, " \[Times] 2^", w - t,
      If[sign == -1, " \[Minus] ", " + "], m[[t + 1]], " = ", expected}]],
      mark[y == expected, "Exact match", "Mismatch"]}],
    line[{label["BITS ABOVE SEED WIDTH"], joinDigits["", StringTake[stripped, k], StringDrop[stripped, k], 13]}],
    txt["Running sum of reciprocal gains    +    remainder    =    4c \[Minus] 1", dim, 12],
    Graphics[{{pale, Rectangle[{0, 0}, {1, 1}]}, {sea, Rectangle[{0, 0}, {spent/ceiling, 1}]}},
      ImageSize -> {560, 13}, PlotRangePadding -> None, AspectRatio -> Full],
    line[{label["SUM"], mono[decimal[spent], sea], label["REMAINDER"], mono[decimal[left]],
      label["CEILING"], mono[ceiling], label["GAIN NOW"], mono[decimal[g[[t + 1]]]]}]}]]

(* Compare the original and shortened segments separately. Failed
   signature matching is inconclusive, so also test both properties. *)
spliceView[x_, r_, low_, i_, j_] := Module[
  {path, short, d1, d2, edgeOK, cmpOK, word, row, maxWidth, sign, ok, cuts},
  path = NestList[tick, x, r];
  short = splice[#, i, j, low] & /@ path;
  d1 = record[path, i, low]; d2 = record[path, j, low];
  edgeOK = (tick /@ Most[short]) === Rest[short];
  cmpOK = (# < First[short] & /@ Rest[short]) === (# < x & /@ Rest[path]);
  maxWidth = Max[width /@ path];
  word[n_] := With[{s = bits[n], p = If[low, width[n] - j, i], k = pad[maxWidth - width[n]]},
    joinDigits[If[low, k, ""] <> StringTake[s, p], StringTake[s, {p + 1, p + j - i}],
      StringDrop[s, p + j - i] <> If[low, "", k]]];
  row[t_] := With[{n = path[[t + 1]], v = short[[t + 1]]},
    {txt[t], mono[n], word[n], mono[bits[v], sea], mono[v, sea],
     If[t == 0, label["seed"], mark[tick[short[[t]]] == v, "yes", "no"]]}];
  sign[a_] := Switch[a, -1, "<", 0, "=", 1, ">"];
  cuts[k_, d_] := {txt[k], mono[Row[d[[1]], "    "]], mono[Row[sign /@ d[[2]], "    "]]};
  ok = d1 === d2;
  stack[{table[Prepend[row /@ Range[0, r],
      label /@ {"Tick", "Value", "Delete peach", "Kept bits", "New value", "Valid tick?"}]],
    table[{label /@ {"Cut after", "D per tick", "Reader state per pair"}, cuts[i, d1], cuts[j, d2]}],
    mark[ok, "Both records agree. The splice is certified.", "Records differ. Inspect the shortened segment directly."],
    line[{mark[edgeOK, "All steps valid", "A step broke"],
      mark[cmpOK, "All seed comparisons preserved", "A seed comparison changed"]}]}]]

(* The two-state width order is a concrete witness. The universal
   argument in the paper has to choose a seed for each comparator. *)
runStrip[checks_, start_, t_] := Row[MapIndexed[Function[{flag, ix},
  With[{j = start + First[ix] - 1},
    Tooltip[Framed[mono[If[flag, "+", "\[CenterDot]"], If[j == t, White, ink], 12],
      Background -> If[j == t, ink, If[flag, mint, sand]], FrameStyle -> White,
      FrameMargins -> {{4, 4}, {3, 3}}], Row[{"Tick ", j, If[flag, "    Run found", "    No run"]}]]]], checks]]

waitBoundView[n_, q_, offset_] := Module[
  {w = n + 3 q, a = 2 q, r, t, y, k, x, path, lo, hi, lowOK, highOK, piece, e, xs, missing},
  r = w - q; t = a + Min[n, offset]; e = q (2^q - 1) + 2;
  x = 2^w - 1;
  path = NestList[tick, x, r];
  y = path[[t + 1]]; k = width[y] - w;
  lo = exposed[#, w, True] & /@ Drop[path, a];
  hi = exposed[#, w, False] & /@ Drop[path, a];
  lowOK = hasRun[#, q] & /@ lo; highOK = hasRun[#, q] & /@ hi;
  missing = Pick[Range[a, r], lowOK, False];
  piece[low_] := If[low, joinDigits["", StringTake[bits[y], k], StringDrop[bits[y], k], 13],
    joinDigits[StringDrop[bits[y], -k], StringTake[bits[y], -k], "", 13]];
  xs = bits[x];
  stack[{line[{label["WIDTH W"], bold[w], label["SEED"], mono[x, ink, 13], label["TICK"], bold[t],
     label["BITS GAINED"], bold[k], label["RUN SOUGHT"], mono[StringRepeat["1", q]]}],
    table[{{label["Alignment"], label["Seed above current iterate"], label["Run in peach?"]},
      {txt["Low"], Column[{mono[pad[k] <> xs, dim, 13], piece[True]}, Spacings -> .2],
        mark[lowOK[[t - a + 1]], "yes", "no"]},
      {txt["High"], Column[{mono[xs <> pad[k], dim, 13], piece[False]}, Spacings -> .2],
        mark[highOK[[t - a + 1]], "yes", "no"]}}],
    line[{label["TICKS"], mono[Row[{a, " \[RightArrow] ", r}]], txt["+   run present      \[CenterDot]   absent      dark square   selected tick", dim, 12]}],
    Grid[{{label["LOW"], runStrip[lowOK, a, t]}, {label["HIGH"], runStrip[highOK, a, t]}},
      Alignment -> Left, Spacings -> {.8, .15}],
    line[{label["LOW MISSES"], mono[If[missing === {}, "none", Row[missing, ", "]], clay, 12]}],
    line[{mark[Min[width /@ path] >= w, "No width drop", "Width drops"], label["THROUGH TICK"], bold[r],
      label["N"], bold[n], label["WIDTH BAND"], mono[Row[{n, " \[Dash] ", n + 2^q + 5 q - 1}]],
      label["E"], bold[e]}]}]]

rangeControl[v_, max_, min_:0] := Manipulator[v, {min, max, 1}, Appearance -> "Labeled",
  AnimationRate -> 2, ImageSize -> 250]
