(* A JK bit sampled once per 12 shortcut steps. Run through 1. *)
ClearAll[shortcut, jkTick];
shortcut[x_Integer] := If[EvenQ[x], x/2, (3 x + 1)/2];
jkTick[x : (1 | 2), {j : (0 | 1), k : (0 | 1)}] :=
  Nest[shortcut, BitOr[x, 4 j, 8 k], 12];

(* Full states 2 and 1 encode Q = 0 and Q = 1 respectively. *)
commands = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
results = Table[jkTick[x, cmd], {cmd, commands}, {x, {2, 1}}];
Print["{J,K} -> full states for Q = 0, 1"];
MapThread[Print[#1, " -> ", #2] &, {commands, results}];
If[results =!= {{2, 1}, {1, 1}, {2, 2}, {1, 2}}, Exit[1]];

(* FoldList passes the complete integer to the next clock unchanged. *)
inputs = {{1, 0}, {0, 0}, {1, 1}, {1, 1}, {0, 1}, {0, 0}};
states = FoldList[jkTick, 2, inputs];
Print["Initial Q, then set, hold, toggle, toggle, reset, hold: ", Mod[states, 2]];
