(* Run with WolframKernel -noinit -script notebooks/tests/SmallMachineArithmetic.wls *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "..", "SmallMachineArithmetic.wl"}]];

check[ok_, id_] := If[!TrueQ[ok], Print["FAILED ", id]; Exit[1]];

(* Decode the original table as in claude/machines/show.py, independent of the
   arithmetic catalogue. A terminating zero tail in three states has at most
   two transient transitions. Drop the first emitted digit. *)
decode[c_] := Partition[QuotientRemainder[#, 2] & /@ Reverse[IntegerDigits[c, 6, 6]], 2];
tick[table_, x_] := Module[{q = 0, out, digits},
  digits = Table[
    {q, out} = table[[q + 1, digit + 1]]; out,
    {digit, Join[Reverse[IntegerDigits[x, 2]], {0, 0}]}];
  FromDigits[Reverse[Rest[digits]], 2]];

check[MachineCodes[] === Sort[{11286, 23643, 28724, 315, 1611, 20358, 23649, 321,
  17169, 28350, 13814, 40338, 9450, 14252, 13820, 40554, 1494, 14031,
  14247, 13815, 40374, 17262, 10134, 25902}], "representatives in notes/small-machine-families.md"];
Do[
  rows = decode[code];
  inputs = Join[Range[0, 511], {2^100 + 13, 2^127 - 1}];
  outputs = tick[rows, #] & /@ inputs;
  check[(MachineValue[code, #] & /@ inputs) === outputs, {"tick", code}];
  (* For a six-bit target, any witness can be shortened to nine bits. After
     one dropped and six retained digits, a shortest path emitting only zeros
     to a state with a silent zero tail has at most two edges. *)
  check[Select[Range[0, 63], MachineOutputQ[code, #] &] ===
    Union[Select[outputs, # < 64 &]], {"image", code}],
  {code, MachineCodes[]}];

check[NestList[MachineValue[17169, #] &, 15, 5] === {15, 30, 27, 60, 54, 15}, "17169 cycle"];
check[MachineValue[17169, 2^5000] === 3 2^4999, "long input"];
check[Quiet[MachineValue[17169, -1]] === $Failed, "negative input"];
check[Quiet[MachineOutputQ[17169, 1/2]] === $Failed, "noninteger target"];
check[Quiet[MachineRules[0]] === $Failed, "unknown machine"];
Print["PASS 24 machines, 514 inputs and 64 image tests each, 17169 cycle, long input and invalid arguments."];
Exit[0];
