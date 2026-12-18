(* CopyFlip.wl - the copy-flip machine (table 1494 of paper/small-machines.md) as Boolean expressions,
   in the style of InfiniteBooleanMachines.nb.  Lists are written high wire first, as in that notebook.
   Written by Claude and checked only against a Python transcription of the same formulas
   (all inputs below 2^15); not yet run in Mathematica. *)

(* p[i] is True when a flip is pending at wire i.  Wire 0 is the low wire.
     p[0] = False,  p[1] = x0,
     p[i+1] = (x[i] && !p[i]) || (!x[i] && x[i-1] && !p[i-1])
   Output wire i is  x[i+1] XOR p[i+1].  An n-wire input gives n+1 output wires. *)
copyFlip[x_List] := Module[{b = Reverse[x], n = Length[x], xx, p},
  xx[i_] := If[0 <= i < n, b[[i + 1]], False];
  p[i_] := p[i] = Which[
     i <= 0, False,
     True, BooleanMinimize[(xx[i - 1] && ! p[i - 1]) || (! xx[i - 1] && xx[i - 2] && ! p[i - 2])]];
  Reverse@Table[BooleanMinimize[Xor[xx[i + 1], p[i + 1]]], {i, 0, n}]]

(* Examples:
   copyFlip[{x2, x1, x0}]                    symbolic three-wire machine
   copyFlip[{True, False, True, True}]       11 -> {True, True, True, False, False} = 28
   NestList[copyFlip, {True, False, True, True}, 3]   the cycle 11 -> 28 -> 58 -> 11 (with leading False wires) *)
