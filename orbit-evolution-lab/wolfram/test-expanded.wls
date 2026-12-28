(* Check the saved statistics and viewer without opening any search ledgers. *)
here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "ExpandedGrouping.wl"}]];
If[Head[Get[FileNameJoin[{here, "ExpandedGrouping.nb"}]]] =!= Notebook, Exit[1]];
Begin["OrbitEvolutionLab`ExpandedGrouping`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["FAILED: ", msg]; Exit[1]];

data = readData[snapshot];
check[AssociationQ[data], "incomplete or missing groupings-expanded/stats.json"];
check[Head[panel[data]] === DynamicModule && Head[panel[$Failed]] === Style, "interactive view"];
check[!validQ[KeyDrop[data, "paired"]], "missing paired outcomes"];
check[hit[Null] === FromCharacterCode[8212] && hit[1] === 1, "first hit labels"];

check[!validPathsQ[data, KeyDrop[data["paths"], "word"]], "missing path"];
check[survivors[data, "structure", 2, 64] === {13,5,7,11,4,3,0}, "structural exclusion"];
check[survivors[data, "directed", 2, 64] === {6,3,5,6,3,2,1}, "directed path"];
check[Last[survivors[data, "uniform", 2, 64]] === 3 &&
  AllTrue[{"uniform","directed"}, Last[survivors[data, #, 2, 128]] === 0 &], "direct catch-up"];

check[Lookup[Take[lineage[data["paths"], 2, 64], -3], "at"] === {3444,5438,14281},
  "preserved lineage"];
check[Length[First[lineageTable[data, 2, 64]]] === 13, "twelve ancestors including the winner"];
(* Parse the exact rate strings as numbers, without evaluating saved text. *)
rate[arm_, seed_, cap_] := With[{s = winner[run[data, arm, seed], cap]["rho"]},
  If[StringStartsQ[s, "-"], -1, 1] *
    (Divide @@ PadRight[FromDigits /@ StringSplit[StringDelete[s, "-"], "/"], 2, 1])];

Do[
  r = run[data, arm, seed];
  check[r["arm"] === arm && r["seed"] === If[MemberQ[{"uniform", "directed"}, arm], 0, seed],
    {arm, seed, "run selection"}];
  Do[
    first = r["first"][ToString[cap]];
    atMost = r["first_at_most"][ToString[cap]];
    rho = rate[arm, seed, cap];
    check[SameQ[IntegerQ[first], rho < 1/4] && SameQ[IntegerQ[atMost], rho <= 1/4] &&
      (first === Null || 1 <= atMost <= first <= r["attempts"]), {arm, seed, cap, "first hits"}],
    {cap, caps}],
  {arm, arms}, {seed, seeds}];

Do[
  Do[
    scores = Table[Sign[rate[p["arm"], seed, cap] - rate[p["against"], seed, cap]], {seed, seeds}];
    check[Lookup[p, {"wins", "ties", "losses"}] === (Count[scores, #] & /@ {-1, 0, 1}),
      {p["arm"], p["against"], cap, "paired rates"}],
    {p, pairs[data, cap]}];
  check[Head[outcomes[data, cap]] === Grid && Length[First[outcomes[data, cap]]] == 11,
    {cap, "paired table"}];
  Do[
    check[Head[lineageTable[data, seed, cap]] === Grid, {seed, cap, "ancestry"}];
    check[Head[prefixTable[data, seed, cap]] === Grid &&
      Length[First[prefixTable[data, seed, cap]]] == 7, {seed, cap, "prefix counts"}];
    check[Head[comparison[data, seed, cap]] === Grid && Length[First[comparison[data, seed, cap]]] == 7 &&
      Head[diversity[data, seed]] === Grid && Length[First[diversity[data, seed]]] == 7,
      {seed, cap, "six methods"}],
    {seed, seeds}],
  {cap, caps}];
Print["Expanded grouping view checks passed."];
End[];
Exit[0];
