(* ::Package:: *)

(* From the repository root, Get["notebooks/SmallMachineArithmetic.wl"] *)
BeginPackage["SmallMachineArithmetic`"];

MachineCodes::usage = "MachineCodes[] lists the 24 representative table codes.";
MachineRules::usage = "MachineRules[c] returns the catalogue record for c. \"base\" is {F[0],F[1]}. Each row {m,r,a,b,p,d} in \"rules\" means F[m n+r] = p F[a n+b]+d for m n+r >= 2.";
MachineValue::usage = "MachineValue[c,x] computes one tick F[x] of machine c for a nonnegative integer x.";
MachineOutputQ::usage = "MachineOutputQ[c,y] tests whether some nonnegative integer x has MachineValue[c,x] == y.";
MachineRules::code = "Unknown representative `1`. Use MachineCodes[] for the list.";
MachineValue::input = MachineOutputQ::input = "Expected a nonnegative integer, received `1`.";

Begin["`Private`"];

file = FileNameJoin[{DirectoryName[$InputFileName], "..", "results", "small-machine-arithmetic.json"}];
records = Association @ Map[#["code"] -> # &, Import[file, "RawJSON"]["machines"]];

(* Index the recurrence once. Each tick then needs just one lookup per reduction. *)
index[rules_] := Table[
  SelectFirst[rules, Mod[i, #[[1]]] == #[[2]] &],
  {i, 0, Apply[LCM, rules[[All, 1]]] - 1}];
dispatch = Map[index[#["rules"]] &, records];

MachineCodes[] := Sort[Keys[records]];
MachineRules[c_] := If[KeyExistsQ[records, c], records[c],
  Message[MachineRules::code, c]; $Failed];

MachineValue[c_, x_Integer?NonNegative] := Module[
  {rec = MachineRules[c], rows, n = x, scale = 1, offset = 0, m, r, a, b, p, d},
  If[rec === $Failed, Return[$Failed]];
  rows = dispatch[c];
  (* Maintain F[x] == scale F[n] + offset without recursive kernel calls. *)
  While[n >= 2,
    {m, r, a, b, p, d} = rows[[1 + Mod[n, Length[rows]]]];
    n = a Quotient[n, m] + b;
    offset += scale d;
    scale *= p];
  offset + scale rec["base"][[1 + n]]];
MachineValue[_, x_] := (Message[MachineValue::input, x]; $Failed);

MachineOutputQ[c_, y_Integer?NonNegative] := Module[{rec = MachineRules[c], rows, q},
  If[rec === $Failed, Return[$Failed]];
  rows = rec["image"];
  (* Read the target most significant digit first, starting at state zero. *)
  q = Fold[rows[[1 + #1, 2 + #2]] &, 0, IntegerDigits[y, 2]];
  rows[[1 + q, 1]] == 1];
MachineOutputQ[_, y_] := (Message[MachineOutputQ::input, y]; $Failed);

End[];
EndPackage[];
