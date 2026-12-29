(* Read the released audit table offline. No search or graph evaluation. *)
BeginPackage["OrbitEvolutionLab`BlindAudit`"];
BlindAuditView::usage = "BlindAuditView[] compares locked 1494 readers on the released records.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
  "experiments", "groupings-audit", "results.csv"}]];
header = {"study", "method", "seed", "cap", "states", "reader", "proof", "id",
          "word", "min_width", "status"};
studies = <|"pilot" -> "Pilot", "expanded" -> "Expanded development run"|>;
caps = <|"pilot" -> {16, 32, 64}, "expanded" -> {64, 128, 256}|>;
names = <|"uniform" -> "Uniform", "directed" -> "Directed", "random" -> "Random",
          "neutral" -> "Neutral", "evolution" -> "Archive", "structure" -> "Structure"|>;
methods[s_] := If[s === "pilot", Most[Keys[names]], Keys[names]];
fixedQ[m_] := MemberQ[{"uniform", "directed"}, m];
seeds = Range[0, 7];
ids = Range[91];
statuses = {"all", "domain", "open"};
labels = <|"all" -> "All widths", "domain" -> "Width only", "open" -> "Open"|>;
colors = <|"all" -> RGBColor["#006A63"], "domain" -> RGBColor["#73439D"],
           "open" -> RGBColor["#5B6875"]|>;
expected = Sort[Join @@ Flatten[Table[
    Tuples[{{s}, {m}, If[fixedQ[m], {0}, seeds], caps[s]}],
    {s, Keys[studies]}, {m, methods[s]}], 1]];

(* Index by study, method, seed and cap. Preserve repeated words by record ID. *)
validSlotQ[rows_, records_] := Module[{r = First[rows]},
  Length[rows] === Length[ids] && rows[[All, 8 ;; 10]] === records &&
  SameQ @@ rows[[All, 5 ;; 7]] && IntegerQ[r[[5]]] && 5 <= r[[5]] <= r[[4]] &&
  StringMatchQ[r[[6]], RegularExpression["[0-9a-f]{64}"]] &&
  StringMatchQ[r[[7]], "Proof" ~~ Repeated[DigitCharacter, {3}]] &&
  ContainsOnly[rows[[All, 11]], statuses]];
prepare[raw_] := Module[{groups, records},
  If[!MatrixQ[raw] || First[raw] =!= header ||
     Length[raw] =!= 1 + Length[expected] Length[ids], Return[$Failed]];
  groups = Map[SortBy[#, Function[r, r[[8]]]] &, GroupBy[Rest[raw], Take[#, 4] &]];
  If[Sort[Keys[groups]] =!= expected, Return[$Failed]];
  records = First[Values[groups]][[All, 8 ;; 10]];
  If[records[[All, 1]] =!= ids ||
     !AllTrue[records, StringMatchQ[#[[2]], RegularExpression["[GS]+"]] &&
        IntegerQ[#[[3]]] && #[[3]] >= 0 &] ||
     !AllTrue[Values[groups], validSlotQ[#, records] &], Return[$Failed]];
  <|"records" -> records, "slots" -> Map[Function[g,
     <|"states" -> g[[1, 5]], "reader" -> g[[1, 6]], "proof" -> g[[1, 7]],
       "outcomes" -> g[[All, 11]], "counts" -> Lookup[Counts[g[[All, 11]]], statuses, 0]|>],
     groups]|>
];
readData[file_] := Quiet[Check[prepare[Import[file, "CSV"]], $Failed]];

slot[d_, s_, m_, seed_, cap_] := d["slots"][{s, m, If[fixedQ[m], 0, seed], cap}];
outcome[x_] := Style[labels[x], Bold, colors[x]];
comparison[d_, s_, seed_, cap_, id_] := Grid[Prepend[
    Table[With[{r = slot[d, s, m, seed, cap]},
      Join[{names[m], If[fixedQ[m], "—", seed], r["states"],
       Tooltip[Style[StringTake[r["reader"], 10], FontFamily -> "Courier"], r["reader"]],
       r["proof"]}, r["counts"], {outcome[r["outcomes"][[id]]]}]], {m, methods[s]}],
    Style[#, Bold, RGBColor["#19364B"]] & /@ {"Method", "Seed", "States", "Reader",
      "Proof", "All widths", "Width only", "Open", "Record " <> ToString[id]}],
    Alignment -> {{Left, {Right}}, Center}, Spacings -> {1.2, .65},
    Dividers -> {None, {False, True}}, Background -> {None, {White, {RGBColor["#F1F6FA"], White}}}];

recordLine[d_, n_] := With[{r = d["records"][[n]]},
  Column[{Row[{Style["Record " <> ToString[n], Bold], Spacer[20],
              StringLength[r[[2]]], " moves", Spacer[20], "Initial width ≥ ", r[[3]]}],
    Style[StringRiffle[StringJoin /@ Partition[Characters[r[[2]]], UpTo[48]], "\n"],
          FontFamily -> "Courier", Bold]}]];
recordGrid[d_, s_, m_, seed_, cap_, id_, choose_] := With[{r = slot[d, s, m, seed, cap]},
  Grid[Partition[Table[With[{n = i, x = r["outcomes"][[i]]},
    Tooltip[Button[Style[ToString[n], Bold, If[id === n, White, colors[x]]],
      choose[n], Background -> If[id === n, colors[x], White], ImageSize -> {43, 25},
      Appearance -> "Palette"], Row[{recordLine[d, n], "    ", labels[x]}]]], {i, ids}], 13],
    Spacings -> {.3, .2}]];

panel[$Failed] := Style["Check the header and complete set of records in groupings-audit/results.csv.", Darker[Red]];
panel[d_Association] := DynamicModule[{study = "expanded", seed = 2, cap = 64, id = 21, method = "structure"},
  Column[{
    Row[{SetterBar[Dynamic[study, (study = #; cap = 64; method = "directed") &], Normal[studies]],
         Spacer[28], Style["Reporting cap   ", Bold], Dynamic[SetterBar[Dynamic[cap], caps[study]]]}],
    Row[{Style["Seed   ", Bold], SetterBar[Dynamic[seed], seeds], Spacer[24],
         "Uniform and Directed use a single run each."}],
    Dynamic[recordLine[d, id], TrackedSymbols :> {id}],
    Dynamic[comparison[d, study, seed, cap, id], TrackedSymbols :> {study, seed, cap, id}],
    "Each row counts all 91 records. Hover over a reader to see its full hash.",
    Row[{Style["Browse records for   ", Bold],
         Dynamic[SetterBar[Dynamic[method], Normal[KeyTake[names, methods[study]]]]]}],
    Row[{"Select a record to compare it above.    ", Row[outcome /@ statuses, Spacer[20]]}],
    Dynamic[recordGrid[d, study, method, seed, cap, id, Function[n, id = n]],
      TrackedSymbols :> {study, method, seed, cap, id}]
  }, Spacings -> 1.3]];
BlindAuditView[] := panel[readData[snapshot]];
End[];
EndPackage[];
