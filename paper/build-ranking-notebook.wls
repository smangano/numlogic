(* Run with WolframKernel -noinit -noprompt -script paper/build-ranking-notebook.wls
   No front end is needed to build it.
   The saved outputs initialize independently and do not read any files. *)
base = DirectoryName[ExpandFileName[$InputFileName]];
target = FileNameJoin[{DirectoryName[base], "notebooks", "CollatzSynchronousRankings.nb"}];
Begin["NumlogicRankingLab`"];
Global`raw = ReadList[FileNameJoin[{Global`base, "ranking-lab.wl"}], Hold[Expression]];
End[];
AppendTo[$ContextPath, "NumlogicRankingLab`"];
defs = Apply[CompoundExpression, Hold[Evaluate[Join @@ raw]], {1}];
ReleaseHold[defs];

(* Verification doubles as a guard against accidental changes to the sign,
   the endpoint of the parity window, or which terms the order compares. *)
verify[ok_, name_] := If[TrueQ[ok], Print["PASS   ", name],
  Print["FAILED   ", name]; Exit[1]];
verify[And @@ Table[readout[scan[i, False]] == tick[i], {i, 1, 4095, 2}] &&
  {tick[9], other[9]} == {14, 22}, "Odd scanner versus shortcut arithmetic"];
verify[NestList[other, 7, 10] === {7, 11, 17, 42, 21, 32, 16, 8, 4, 2, 1} &&
  And @@ Table[lower[key[other[i]], key[i]], {i, 2, 4095}] &&
  !lower[key[tick[17]], key[17]], "U orbit, strict drops and a T counterexample"];
verify[Last[trial[27, "T", "Number", 48, 1]] &&
  !Last[trial[27, "T", "Number", 48, 27]] &&
  !Last[trial[7, "U", "Key", 1, 1]] &&
  FirstPosition[trial[27, "T", "Number", 100, 1][[2]], True] === {59},
  "First seed comparison and cutoff"];
verify[And @@ Flatten[Table[Last[walk[mode, s, 3 + 2 k]] == Last[walk[mode, s, 3]],
  {mode, {"Stay", "Swap", "To A", "To B"}}, {s, 0, 1}, {k, 0, 5}]] &&
  pump[True, 2] == 129407 && Nest[tick, 129407, 5] == 982691 &&
  FirstPosition[NestList[tick, 4095, 101], 1] === {102} &&
  !MemberQ[NestList[tick, 4095, 101], 129407], "Two-state extension and orbit check"];
verify[And @@ Flatten[Table[Module[{p, m, s, g, y, sum, rem},
    {p, m, s, g, y, sum, rem} = lift[sg, h, w, c, t];
    y == p[[t + 1]] && sum + rem == 4 c - 1 && rem > 0 &&
      Mod[Most[p], 2] === Mod[Most[m], 2] && OddQ[Last[p] - Last[m]]],
  {sg, {-1, 1}}, {h, {1, 3, 9}}, {w, {5, 12, 20}}, {c, {1, 5, 17, 27}}, {t, 0, w}]] &&
  Nest[minus, 4097, 12] == 531442, "Both signs and exact reciprocal identity"];

cutSeeds = {63, 91, 99, 127, 255, 4095};
verify[And @@ Flatten[Table[Module[{p = NestList[tick, x, r], z, di, dj},
    z = splice[#, i, j, low] & /@ p;
    di = record[p, i, low]; dj = record[p, j, low];
    Min[width /@ p] > j && Min[di[[1]], dj[[1]]] >= -3 && Max[di[[1]], dj[[1]]] <= 2 &&
    (di =!= dj || ((tick /@ Most[z]) === Rest[z] &&
      (# < x & /@ Rest[p]) === (# < First[z] & /@ Rest[z])))],
  {x, cutSeeds}, {r, 1, 3}, {low, {True, False}}, {i, 1, width[x] - 2},
  {j, i + 1, width[x] - 1}]] &&
  (splice[#, 1, 3, True] & /@ {63, 95, 143, 215}) === {15, 23, 35, 53},
  "Interior cuts and preserved steps and comparisons"];
verify[And @@ Flatten[Table[With[{w = n + 3 q},
  With[{p = NestList[tick, 2^w - 1, w - q]},
    Min[width /@ p] == w && And @@ (hasRun[exposed[#, w, False], q] & /@ Drop[p, 2 q])]],
  {n, 6, 24}, {q, 2, 4}]] &&
  Select[Range[4, 16], !hasRun[exposed[Nest[tick, 2^18 - 1, #], 18, True], 2] &] === {4, 7, 12, 16},
  "High-aligned runs and low-aligned exceptions"];

(* Store real controls, not pictures. The separate context keeps the reader's
   own x, n, tick, etc. intact. Each output can be copied on its own. *)
box[panel_] := With[{init = defs, b = ToBoxes[panel, StandardForm]},
  Append[b, Initialization :> ReleaseHold[init]]]
card[controls_, body_] := Framed[Column[{
    Column[controls, Spacings -> .65],
    Graphics[{pale, Rectangle[]}, AspectRatio -> Full, ImageSize -> {608, 2}], body},
    Alignment -> Left, Spacings -> .9], FrameMargins -> 15,
    FrameStyle -> RGBColor[.78, .84, .85], Background -> White, RoundingRadius -> 5]
control[caption_, widget_] := Row[{Pane[label[caption], 83], widget}]
buttons[v_, range_] := SetterBar[v, range]
reset[action_] := Button["Reset", action, ImageSize -> 62]
SetAttributes[reset, HoldAll];

panels = {
  box[DynamicModule[{seed = 9},
    card[{line[{control["INPUT", rangeControl[Dynamic[seed], 255, 2]],
        buttons[Dynamic[seed], {7, 9, 17, 27, 63}], reset[seed = 9]}]},
      Dynamic[carryView[seed], TrackedSymbols :> {seed}]]]],

  box[DynamicModule[{seed = 7, map = "U", time = 2},
    card[{line[{control["MACHINE", buttons[Dynamic[map], {"T", "U"}]],
        control["SEED", buttons[Dynamic[seed], {7, 9, 17, 27, 63, 127}]],
        reset[{seed, map, time} = {7, "U", 2}]}],
      control["TICK", Dynamic[rangeControl[
         Dynamic[Min[time, Length[NestWhileList[step[map], seed, # != 1 &, 1, 25]] - 2], (time = #) &],
         Length[NestWhileList[step[map], seed, # != 1 &, 1, 25]] - 2],
         TrackedSymbols :> {map, seed}]]},
      Dynamic[rankView[seed, map, time], TrackedSymbols :> {seed, map, time}]]]],

  box[DynamicModule[{seed = 27, map = "T", rule = "Number", horizon = 48, cutoff = 1},
    card[{line[{control["MACHINE", buttons[Dynamic[map], {"T", "U", "S"}]],
      reset[{seed, map, rule, horizon, cutoff} = {27, "T", "Number", 48, 1}]}],
      line[{control["SEED", buttons[Dynamic[seed], {7, 17, 27, 63, 127, 511, 4095}]],
        InputField[Dynamic[seed, If[IntegerQ[#] && 2 <= # <= 65535, seed = #] &],
          Number, FieldSize -> 6, ContinuousAction -> False], txt["2 to 65535", dim, 12]}],
      control["RANK BY", buttons[Dynamic[rule], {"Number", "Width", "Key", "Parity"}]],
      line[{control["TICKS", rangeControl[Dynamic[horizon], 128, 1]],
        control["CUTOFF B", buttons[Dynamic[cutoff], {1, 8, 32, 128}]]}]},
      Dynamic[waitView[seed, map, rule, horizon, cutoff],
        TrackedSymbols :> {seed, map, rule, horizon, cutoff}]]]],

  box[DynamicModule[{low = True, mode = "Swap", start = 0, pairs = 1},
    card[{line[{control["ALIGN", buttons[Dynamic[low], {True -> "Low", False -> "High"}]],
      control["START", buttons[Dynamic[start], {0 -> "A", 1 -> "B"}]],
      reset[{low, mode, start, pairs} = {True, "Swap", 0, 1}]}],
      control["TRANSITION", buttons[Dynamic[mode], {"Swap", "Stay", "To A", "To B"}]],
      control["ADD PAIRS", rangeControl[Dynamic[pairs], 5]]},
      Dynamic[pumpView[low, mode, start, pairs], TrackedSymbols :> {low, mode, start, pairs}]]]],

  box[DynamicModule[{sg = -1, h = 1, w = 12, c = 5, time = 5},
    card[{line[{control["SEED TYPE", buttons[Dynamic[sg], {-1 -> "T   H 2^W \[Minus] c", 1 -> "S   H 2^W + c"}]],
      Button["4097 example", {sg, h, w, c, time} = {1, 1, 12, 1, 12}],
      reset[{sg, h, w, c, time} = {-1, 1, 12, 5, 5}]}],
      line[{control["OFFSET c", buttons[Dynamic[c], {1, 5, 17, 27}]],
        control["FACTOR H", buttons[Dynamic[h], {1, 3, 9}]]}],
      control["WIDTH W", rangeControl[Dynamic[w], 20, 5]],
      control["TICK", Dynamic[rangeControl[Dynamic[Min[time, w], (time = #) &], w],
        TrackedSymbols :> {w}]]},
      Dynamic[liftView[sg, h, w, c, time], TrackedSymbols :> {sg, h, w, c, time}]]]],

  box[DynamicModule[{seed = 63, r = 3, low = True, i = 1, j = 3},
    card[{line[{control["ALIGN", buttons[Dynamic[low], {True -> "Low", False -> "High"}]],
      Button["High example", {seed, r, low, i, j} = {127, 3, False, 5, 6}],
      reset[{seed, r, low, i, j} = {63, 3, True, 1, 3}]}],
      line[{control["SEED", buttons[Dynamic[seed, ({seed, i, j} = {#, 1, 3}) &], cutSeeds]],
        control["TICKS", buttons[Dynamic[r], {1, 2, 3}]]}],
      control["FIRST CUT", Dynamic[SetterBar[Dynamic[i, ({i, j} = {#, Max[j, # + 1]}) &],
        Range[width[seed] - 2]], TrackedSymbols :> {seed}]],
      control["NEXT CUT", Dynamic[SetterBar[Dynamic[j], Range[i + 1, width[seed] - 1]],
        TrackedSymbols :> {seed, i}]]},
      Dynamic[spliceView[seed, r, low, i, j], TrackedSymbols :> {seed, r, low, i, j}]]]],

  box[DynamicModule[{n = 12, q = 2, offset = 0},
    card[{line[{control["TARGET N", rangeControl[Dynamic[n], 24, 6]],
      control["STATES q", buttons[Dynamic[q], {2, 3, 4}]],
      reset[{n, q, offset} = {12, 2, 0}]}],
      control["TICK", Dynamic[rangeControl[Dynamic[2 q + Min[offset, n], (offset = # - 2 q) &],
        n + 2 q, 2 q], TrackedSymbols :> {n, q}]]},
      Dynamic[waitBoundView[n, q, offset], TrackedSymbols :> {n, q, offset}]]]]
};


(* Exposition stays readable even with dynamic evaluation disabled. *)
copy[s_, color_:ink, size_:14] := Cell[s, "Text", FontFamily -> "Helvetica",
  FontSize -> size, FontColor -> color, LineSpacing -> {1.17, 1},
  CellMargins -> {{52, 42}, {4, 5}}]
callout[s_] := Cell[TextData[{StyleBox["Try it    ", FontWeight -> "Bold", FontColor -> sea], s}],
  "Text", FontFamily -> "Helvetica", FontColor -> ink, FontSize -> 14,
  Background -> pale, CellFrameMargins -> {{11, 11}, {8, 8}}, CellMargins -> {{52, 42}, {8, 7}}]
heading[s_] := Cell[s, "Section", FontFamily -> "Helvetica", FontSize -> 22, FontColor -> sea,
  CellMargins -> {{52, 40}, {6, 25}}, CellFrame -> {{0, 0}, {0, 1}}, CellFrameColor -> pale]
demo[i_, title_, caption_, guide_, takeaway_] := Cell[CellGroupData[{
    heading["0" <> ToString[i] <> "    " <> title],
    copy[caption], callout[guide],
    Cell[BoxData[panels[[i]]], "Output", CellLabel -> None, GeneratedCell -> False,
      CellAutoOverwrite -> False, CellMargins -> {{52, 20}, {9, 9}}, ShowCellBracket -> True],
    copy[takeaway, dim, 13]}, Open]]
cells = {
  Cell["NUMLOGIC     /     INTERACTIVE COMPANION                                      DECEMBER 2026",
    "Text", FontColor -> sea, FontFamily -> "Helvetica", FontWeight -> "Bold", FontSize -> 12,
    CellMargins -> {{52, 36}, {8, 26}}],
  Cell["A limit on finite-state ranking proofs for Collatz", "Title",
    FontSize -> 31, FontWeight -> "Bold", FontColor -> ink, FontFamily -> "Helvetica",
    CellMargins -> {{52, 32}, {9, 2}}],
  copy["A guide to the paper by Salvatore R. Mangano and Codex, with mathematical contributions from Claude.", dim, 13],
  copy["Can two machines that differ in a single instruction require different kinds of proof? Follow the same input through both machines. Then give a reader two binary words and ask whether the second represents progress."],
  copy["Open in Wolfram Desktop or Mathematica and enable dynamic content if prompted. The seven panels run independently. Drag a slider or open its playback controls. Reset restores the worked example. No setup files are needed.", sea, 13],
  copy["One tick of shortcut Collatz T halves an even integer and sends an odd integer x to (3x + 1)/2. S uses (3x \[Minus] 1)/2 instead. U changes one instruction inside the binary implementation of T. All three use positive inputs in the experiments, except for the explicitly marked reference orbit in 05."],
  demo[1, "Change one carry instruction",
    "Section 5    Both machines first inspect the units bit. On odd inputs they discard it and read the remaining bits from right to left. With carry a and input bit b, each writes (a + b) mod 2. Only the case a = 0, b = 1 differs. T sets the next carry to 1 and U sets it to 2.",
    "Start at 9, written 1001. Read the table in time order. The two zeros empty the carry. Compare the highlighted column with the one after it. Now choose 7, then an even input.",
    "Read each write row backwards to recover the output, ignoring leading zeros. T sends 9 to 14 while U sends it to 22. The two extra zeros finish any pending carry. The five states consist of a selector, a copy state and three carry states."],
  demo[2, "Watch a rank fall while a number grows",
    "Theorems 7 and 8    Number bit positions from zero on the right. A word is sparse when its ones occupy only even positions or only odd positions. Otherwise it is mixed. Compare the four entries of the key from left to right. The first unequal entry decides.",
    "With seed 7 and U at tick 2, the orbit goes from 17 to 42. The key falls from (0,3,2,0) to (0,3,1,1). Switch to T at the same tick, then go back to the start and play the trajectory.",
    "For sparse words, remove the positions of the unused parity. The key records 0, packed width, an index and the original parity. If the packed word ends in 1 and contains another 1, the index is the next occupied position after 0. Otherwise it is 0. For mixed words the key is (1,p,0,0), where p starts the final same-parity run in the list of occupied positions. All sparse ranks precede all mixed ranks. Each block has the order type of the natural numbers, written \[Omega]. The paper proves that the minimum height for a low-aligned one-step proof for U is \[Omega] + \[Omega]."],
  demo[3, "How long does the reader wait?",
    "Theorem 1    If you can always find a lower rank, you can restart the search there. A well-founded order forbids an infinite chain of such drops. A failure through r ticks means every term, including the seed, exceeds B and no later term ranks below the seed. Equal or incomparable ranks give no drop.",
    "For T at 27, count the downward moves in 48 ticks. Increase the horizon to 59. Try Width, then Parity. Switch to U and Key and test a single tick above B = 1. You can enter your own seed and press Return.",
    "Number uses ordinary order. Width compares bit lengths. Key uses the previous panel. Parity puts every even number below every odd one and ties each group. The plot continues after a cutoff hit and uses a logarithmic vertical axis. For T a finite numerical drop on every seed above 1 would imply Collatz by induction. The paper rules out a common deadline for every fixed synchronous ranking, leaving seed-dependent waits open."],
  demo[4, "Repeat a loop without extending the orbit",
    "Sections 2 and 6    A finite-state reader scans paired bits. Low alignment pairs the units first and high alignment pairs the leading ones first. A dash means the shorter word has ended. From 4095, five actual ticks reach 31103. The last three scan columns all pair padding with 1.",
    "Add pairs of columns. Switch among all four possible actions on two states A and B. Then change the alignment. Which end acquires new ones? Which alignment keeps the gap equal to 1665?",
    "The state at the start of the three columns summarizes everything read earlier. After three identical columns the reader is on a loop of length one or two. Adding two more preserves its decision. If it accepted the original pair, it must accept the new one. This tests the local transition only. The orbit of 4095 reaches 1 at tick 101 and then alternates between 1 and 2. It never visits 129407."],
  demo[5, "Follow the parity decisions of another orbit",
    "Lemma 2 and Sections 10 and 11b    For T, compare H 2^W \[Minus] c with \[Minus]c. For S, compare H 2^W + c with c. The reference magnitude m starts at c and follows S in either case. The first W parity decisions agree because the initial difference contains W factors of two.",
    "Move from tick 0 to W. Each tick consumes one factor of two and each odd input contributes a factor of three. Choose the 4097 example to see six zeros just after the leading 1 at tick 12.",
    "After t ticks with s odd inputs the gain is g = 3^s/2^t. The large orbit equals H 2^W times g, plus or minus the current m. At W the displayed odd H forces opposite endpoint parities. At each tick (4m \[Minus] 1)/g decreases by exactly 1/g. Therefore the sum of reciprocal gains before tick t plus the remaining positive amount equals 4c \[Minus] 1. Calculations are exact. The bar labels are rounded."],
  demo[6, "Cut the same columns out of every word",
    "Sharpened Corollary 9    Choose two interior cuts, counting from the aligned end. Each cut records an arithmetic value D for every adjacent step and the numerical reader's state for every comparison with the seed. The signs compare the portion of each later word seen so far with the portion of the seed.",
    "At 63, cuts 1 and 3 shorten all three steps to 15 \[RightArrow] 23 \[RightArrow] 35 \[RightArrow] 53. Change the second cut to 4 and check the final edge. Select High example to see a different successful splice.",
    "For u \[RightArrow] v, let X and Y be the parts above the bottom p and h bits at the cut. Then D = 2^(1+h\[Minus]p) Y \[Minus] (1+2(u mod 2)) X. It takes only six values, from \[Minus]3 through 2. Matching records suffice to preserve every step and decision. Different records require a direct check. With q reader states and r ticks there are at most (6q)^r records. One more cut forces a repeat. This bounds the width needed to find a failure."],
  demo[7, "See why the aligned end matters",
    "Theorem 11    Use the order that calls a shorter word lower. Two states suffice to remember whether the second word ended first. For q above 2 the same reader fits within the state budget. Take B = 1, W = N + 3q and the smallest word containing W consecutive ones, x = 2^W \[Minus] 1. Look for q consecutive ones entirely beyond the seed.",
    "At N = 12 and q = 2 the seed has 18 bits. Tick 4 exposes 101 at the high end and 111 at the low end. Advance to tick 5. Compare the two rows of run tests as you change N or q.",
    "Through tick W the iterate is 3^t 2^(W\[Minus]t) \[Minus] 1. For 2q \[LessEqual] t \[LessEqual] W \[Minus] q it gains at least q bits and still ends in q ones. High alignment always sees that run. A missing run under low alignment does not imply a rank drop. These particular seeds also rise numerically for W ticks. The proof for arbitrary orders must select the seed to suit the reader."],
  heading["What the simulations leave open"],
  copy["A synchronous reader has only q possible memory states and reads the two words in lockstep. For T, any fixed transitive, well-founded order recognized by such a reader has arbitrarily long failures above every fixed cutoff. The seeds may change when the order, cutoff or waiting time changes."],
  copy["For high alignment and every target N at least as large as the bit length of B, some seed from N through N + 2^q + 5q \[Minus] 1 bits fails for more than N ticks. For low alignment the paper guarantees at least n^(1/E) ticks at arbitrarily large seed widths n, where E = q(2^q \[Minus] 1) + 2. For q = 2 this is the eighth root. A universal linear lower bound for low alignment remains open here."],
  copy["For S the failures can avoid all cycles up to any fixed period. For U a low-aligned proof works in one tick, while high alignment has no bounded wait. These are limits on a method of proving progress. They leave the truth of the Collatz conjecture open.", sea],
  copy["Source guide    paper/synchronous-rankings.tex   \[CenterDot]   output/pdf/synchronous-rankings.pdf\nSimulation code    paper/ranking-lab.wl   \[CenterDot]   paper/build-ranking-notebook.wls", dim, 12]
};
notebook = Notebook[cells, WindowTitle -> "Collatz  |  Synchronous rankings",
  WindowSize -> {980, 900}, WindowMargins -> {{Automatic, Automatic}, {Automatic, Automatic}},
  Background -> White, LightDark -> "Light", StyleDefinitions -> "Default.nb"];
serialize[expr_] := Block[{$ContextPath = {"System`"}},
  ToString[expr, InputForm, CharacterEncoding -> "ASCII", PageWidth -> Infinity]];
content = "(* Content-type: application/vnd.wolfram.mathematica *)\n" <>
  "(* Wolfram Notebook File *)\n(* Generated by paper/build-ranking-notebook.wls *)\n\n" <>
  StringReplace[serialize[notebook], {", Cell[" -> ",\nCell[",
    " Initialization :> ReleaseHold[" -> "\nInitialization :> ReleaseHold["}] <> "\n";
verify[Length[Cases[panels, _DynamicModuleBox, {1}]] == 7 &&
  Length[Cases[panels, HoldPattern[Initialization :> _], Infinity]] >= 7 &&
  Head[ToExpression[content, InputForm]] === Notebook, "Seven standalone output cells and notebook round trip"];
stream = OpenWrite[target, CharacterEncoding -> "ASCII"];
WriteString[stream, content];
Close[stream];
Print["Wrote ", target];
