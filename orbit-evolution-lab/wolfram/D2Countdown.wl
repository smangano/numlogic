(* Offline regression viewer. Only the bundled tables and typed fold are supported.
   All traces below use Wolfram code. Imported JSON is data, never source. *)
BeginPackage["OrbitEvolutionLab`D2Countdown`"];
D2CountdownView::usage = "D2CountdownView[] opens the four scanner controls and the saved proof report.";
D2Trace::usage = "D2Trace[id, x] computes the orbit from x through its initial bit width. Use original, broken, zero_drop or reset as a string.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..", "examples", "d2", "report.json"}]];
names = <|"original" -> "Original", "broken" -> "One emission", "zero_drop" -> "Two emissions", "reset" -> "Reset to A"|>;
states = {"A", "B", "C", "P", "Q"};
base = {{0,0},{1,0},{2,0},{3,0},{2,0},{2,1},{4,0},{4,1},{2,1},{3,1}};
fixedRows = <|"original" -> base, "broken" -> ReplacePart[base, 3 -> {2,1}],
  "zero_drop" -> ReplacePart[base,{3 -> {2,1},4 -> {3,1}}], "reset" -> ReplacePart[base,3 -> {0,1}]|>;
fixedWeights = <|"original" -> {0,1,1,2,2}, "broken" -> {},
  "zero_drop" -> {0,1,0,1,1}, "reset" -> {0,1,1,2,2}|>;
validProgramQ[p_] := AssociationQ[p] && p["body"] === {"fold",{"input"},{"int",0},"advance"} &&
  MatchQ[p["defs"], {_Association}] && With[{f = First[p["defs"]]},
    f["name"] === "advance" && f["params"] === {{"u","int"},{"b","bool"}} &&
    MemberQ[{{"add",{"var","u"},{"digit",{"var","b"}}},{"add",{"digit",{"var","b"}},{"var","u"}}}, f["body"]]];
validCaseQ[c_] := AssociationQ[c] && KeyExistsQ[names, c["id"]] &&
  With[{id = c["id"], w = c["witness"]},
    c["rows"] === fixedRows[id] && c["start"] === 0 && c["potential"] === fixedWeights[id] &&
    c["attempts"] === 792 && c["boundary"] === 36 && StringQ[c["label"]] && StringQ[c["reason"]] &&
    If[id === "original",
      c["verdict"] === "proved" && c["failed"] === Null && w === Null && c["survivors"] === 2,
      c["verdict"] === "refuted" && c["failed"] === If[id === "broken","balance","finish"] &&
      AssociationQ[w] && w["seed"] === 1 && w["orbit"] === {1,1} && c["survivors"] === 0]];
validQ[d_] := AssociationQ[d] && d["format"] === "oel.d2.report.v1" &&
  validProgramQ[d["program"]] && MatchQ[d["cases"], {__Association}] &&
  Sort[Lookup[d["cases"],"id"]] === Sort[Keys[names]] && AllTrue[d["cases"],validCaseQ];
readData[path_] := Quiet[Check[
  If[!FileExistsQ[path] || FileByteCount[path] > 2^20, $Failed,
    With[{d = Import[path,"RawJSON"]}, If[TrueQ[validQ[d]], d, $Failed]]], $Failed]];
getCase[d_, id_] := SelectFirst[d["cases"], #["id"] === id &];

(* The empty word has width 0. Appending two zeros emits the whole tail.
   scan returns one {source, input, destination, emission} row per position. *)
digits[0] = {};
digits[x_Integer?Positive] := Reverse[IntegerDigits[x,2]];
width[x_] := Length[digits[x]];
scan[c_, x_] := Module[{q = c["start"], rows = c["rows"]},
  Table[With[{s = q, r = rows[[2 q + b + 1]]}, q = First[r]; {s, b, q, Last[r]}],
    {b, Join[digits[x], {0,0}]}]];
image[steps_] := FromDigits[Reverse[Rest[steps[[All,4]]]],2];
orbit[c_, x_] := With[{n = width[x]},
  MapIndexed[Function[{y,i}, With[{t = First[i]-1},
    <|"Tick" -> t, "Value" -> y, "Width" -> width[y], "Ones" -> Total[digits[y]], "Left" -> n-t|>]],
    NestList[image[scan[c,#]] &, x, n]]];
D2Trace[id_String, x_Integer?NonNegative] := With[{d = readData[snapshot]},
  If[d === $Failed || !KeyExistsQ[names,id], $Failed, orbit[getCase[d,id], x]]];
seedValue[s_String] := If[StringMatchQ[s, RegularExpression["[0-9]{1,78}"]],
  With[{x = FromDigits[s]}, If[x < 2^256, x, $Failed]], $Failed];

navy = RGBColor["#19364B"]; teal = RGBColor["#006F6D"]; rust = RGBColor["#AA471C"];
indigo = RGBColor["#52508F"]; muted = RGBColor["#506675"]; sky = RGBColor["#EEF4F7"];
title[s_] := Style[s, Bold, navy, 15];
hint[s_] := Style[s, muted, 12];
mono[s_] := Style[s, FontFamily -> "Menlo", navy, 12];
line[s_] := Pane[s, ImageSize -> 730];
ledger[header_, body_] := Grid[Prepend[body, Style[#, Bold, navy] & /@ header],
  Spacings -> {1.6,.55}, Background -> {None, {sky, {White, GrayLevel[.97]}}}];
brief[x_] := With[{s = ToString[x]}, If[StringLength[s] <= 16, s,
  Tooltip[StringTake[s,7] <> "…" <> StringTake[s,-6], s]]];
bitText[x_] := If[x === 0,"∅",StringRiffle[StringJoin /@ Partition[Characters[IntegerString[x,2]],UpTo[72]],"\n"]];
badge[c_] := Framed[Row[{
  hint["Saved result     "], If[c["verdict"] === "proved", Style["Proved for every width", Bold, teal],
    Style["Refuted by 1 → 1", Bold, rust]], Spacer[32],
  hint["Finite screen     "], Style[Row[{c["survivors"], " of ", c["attempts"], " survived"}], Bold, navy],
  Spacer[24], hint["Inputs 0 through 7"]}], FrameStyle -> None, Background -> sky,
  FrameMargins -> {{12,12},{9,9}}];

(* Shared view of the finite orbit. The chart includes the configuration at expiry. *)
chart[trace_, t_] := Module[{n = Length[trace]-1, points, hi},
  points[k_] := Transpose[{Range[0,n], Lookup[trace,k]}];
  hi = Max[1, Max[Lookup[trace,"Width"]]];
  Graphics[{
    {GrayLevel[.88],Line[{{t,0},{t,hi}}]},
    {rust, AbsoluteThickness[2], Line[points["Width"]], AbsolutePointSize[10], Point[points["Width"][[t+1]]]},
    {indigo, Dashed, AbsoluteThickness[2], Line[points["Left"]], AbsolutePointSize[7], Point[points["Left"][[t+1]]]},
    {teal, AbsoluteThickness[1.8], Line[points["Ones"]], AbsolutePointSize[5], Point[points["Ones"][[t+1]]]}},
    Frame -> True, FrameStyle -> muted, FrameLabel -> {"Tick","Bits or ticks"},
    FrameTicks -> {{Range[0, hi, Ceiling[hi/5]],None},{Union[Range[0,n,Max[1,Ceiling[n/10]]],{n}],None}},
    PlotRange -> {{0, Max[1,n]}, {0,hi}}, PlotRangePadding -> Scaled[.045],
    ImageSize -> 530, AspectRatio -> .36, Background -> White]];
orbitView[trace_, t_] := With[{r = trace[[t+1]], last = Last[trace]["Value"]},
  Column[{
    Row[{chart[trace,t], Spacer[10], Column[{
      hint["Selected tick"], Style[Row[{r["Tick"],"   /   ",Length[trace]-1}],Bold,navy,17],
      Grid[{{Style["Width",rust],r["Width"]},{Style["Ones",teal],r["Ones"]},
        {Style["Time left",indigo],r["Left"]}},Alignment -> {{Left,Right}},Spacings -> {1,.6}],
      If[r["Ones"] <= r["Left"], Style["Ones ≤ time left",teal],Style["Ones > time left",Bold,rust]]}]}],
    Row[{title["Value   "],mono[brief[r["Value"]]],Spacer[24],hint["Binary, high bit first"]}],
    mono[bitText[r["Value"]]],
    If[last === 0,Style["This seed is zero at expiry.",teal,Bold],
      Style[Row[{"This seed misses the deadline. Value at expiry   ",brief[last]}],rust,Bold]],
    hint["Curves can coincide. Use the selected tick to read all three values."]}, Spacings -> .65]];

weights[c_] := If[c["potential"] === {}, fixedWeights["original"], c["potential"]];
balance[h_, {q_,b_,r_,e_}] := {h[[q+1]]+b,h[[r+1]]+e};
equation[{u_,v_}] := Style[Row[{u,If[u === v," = "," ≠ "],v}],If[u === v,teal,rust],Bold];
weightNote[c_] := If[c["potential"] === {},
  Style["No normalized law. The rows below test the original weights for comparison.", rust],
  Row[{"State weights    ", Row[MapThread[Row[{#1," = ",#2}] &, {states,c["potential"]}],Spacer[16]]}]];
scanView[c_, r_] := Module[{x = r["Value"], steps, sums, end, h = weights[c], n = r["Width"]},
  steps = scan[c,x]; sums = FoldList[Plus,0,digits[x]]; end = Last[steps][[3]];
  Column[{
    If[r["Left"] === 0, Style["The clock has expired. This extra scan illustrates the next tick.",rust],
      hint["Scan from low to high. The fold updates u only on input digits. Two extra zeros flush the scanner."]],
    Row[{title["One tick    "], mono[brief[x]],"  →  ",mono[brief[image[steps]]],Spacer[25],
      "Ends in  ",Style[states[[end+1]],Bold,navy],Spacer[20],"Ones lost   ",r["Ones"]-Total[digits[image[steps]]]}],
    weightNote[c],
    Pane[ledger[{"Position","Read","State","Emit","Output","Fold u","Balance"},
      MapIndexed[Function[{s,index}, With[{i = First[index]},
        {If[i <= n,i-1,Style[Row[{"Flush ",i-n}],indigo]], s[[2]],
         Row[{states[[s[[1]]+1]]," → ",states[[s[[3]]+1]]}], s[[4]],
         If[i === 1,Style["Drop",rust],"Keep*"],
         If[i <= n,Row[{sums[[i]]," → ",sums[[i+1]]}],"—"],equation[balance[h,s]]}]],steps]],
      ImageSize -> {730,UpTo[235]}, Scrollbars -> Automatic],
    hint["* Discard high zeros after the scan. Balance compares starting weight + input with ending weight + emission."]
    },Spacings -> .85]];

explain = <|
  "original" -> "Initially the number of ones is at most the width. Every positive input leaves A. The two extra zeros take it to C, whose weight is 1. So the count falls by one as the clock does. Zero stays zero. At expiry no ones can remain.",
  "broken" -> "B now emits 1 on input 0. The original weights fail on this row. The fixed point at 1 independently refutes the deadline.",
  "zero_drop" -> "Both emissions from B changed. All rows balance, but C weighs zero. A positive input loses no ones. The fixed point at 1 refutes the deadline.",
  "reset" -> "All ten rows still balance with exactly the original weights. On 1 the two extra zeros lead from B back to A, with weight zero. This keeps 1 fixed."|>;
proofView[p_, c_] := Module[{h = weights[c], id = c["id"], cell, formula},
  formula = If[First[p["defs"]]["body"][[2]] === {"var","u"}, "u + digit(b)", "digit(b) + u"];
  cell[q_,b_] := With[{i = 2 q+b+1}, With[{s = c["rows"][[i]]},
    {Style[Row[{states[[First[s]+1]], "  /  ", Last[s]}],If[s === base[[i]], navy, rust]],
     equation[balance[h,Join[{q,b},s]]]}]];
  Column[{
    title["D2.1    The proposed measurement"],
    mono["advance(u : int, b : bool) = " <> formula <> "\nR(input) = fold(input, 0, advance)"],
    hint["Each 1 adds one. The proposed invariant is R(current word) ≤ ticks remaining."],
    Row[{Style[c["attempts"],Bold,navy]," candidates    →    ",Style[c["boundary"],Bold,navy],
      " after start and expiry    →    ",Style[c["survivors"],Bold,navy]," after sample steps"}],
    title["D2.2    Why the deadline holds or fails"], weightNote[c],
    ledger[{"State","0 → state / out","Balance","1 → state / out","Balance"},
      Table[Join[{states[[q+1]]},cell[q,0],cell[q,1]], {q,0,4}]],
    line[explain[id]], hint["Changed transitions are orange. Each comparison checks H(state) + bit = H(next) + emission."],
    OpenerView[{"Recorded evidence",Column[{line[c["reason"]],
      mono[ExportString[p,"RawJSON","Compact" -> False]]}]}]
    }, Spacings -> .7]];

panel[$Failed] := Style[Column[{"Unable to load the D2 countdown report.",snapshot,
  "Keep D2Countdown.wl beside the notebook and restore the matching examples/d2/report.json."}],rust];
panel[d_Association] := DynamicModule[{id = "original", seed = "7", t = 0, mode = "Orbit"},
  Column[{
    SetterBar[Dynamic[id, (id = #; t = 0) &], Normal[names]],
    Dynamic[badge[getCase[d,id]],TrackedSymbols :> {id}],
    Row[{Style["Seed   ",Bold,navy], InputField[Dynamic[seed,(seed = #; t = 0) &],String,
      FieldSize -> 17, ContinuousAction -> False], Spacer[15],hint["Examples   "],
      Button["7",seed = "7"; t = 0], Button["63",seed = "63"; t = 0],
      Button["1",seed = "1"; t = 0], Button["0",seed = "0"; t = 0]}],
    SetterBar[Dynamic[mode], {"Orbit","Bit scan","Proof audit"}],
    Dynamic[With[{c = getCase[d,id], x = seedValue[seed]},
      Which[mode === "Proof audit",proofView[d["program"],c],
        x === $Failed, Style["Enter a decimal integer from 0 through 2^256 − 1 and press Return.",rust],
        True,With[{trace = orbit[c,x], n = width[x], tab = mode},
          Column[{If[n === 0,hint["The empty word has no ticks left."],
            Row[{Button["Previous",t = Max[0,t-1]],Slider[Dynamic[t],{0,n,1},ImageSize -> 315],
              Button["Next",t = Min[n,t+1]], Spacer[15],"Tick  ",Dynamic[t]," / ",n}]],
            Dynamic[If[tab === "Orbit",orbitView[trace,t],scanView[c,trace[[t+1]]]], TrackedSymbols :> {t}]
          }, Spacings -> .7]]]], TrackedSymbols :> {id,seed,mode}]
    }, Spacings -> 1.1]];
D2CountdownView[] := panel[readData[snapshot]];
End[];
EndPackage[];
