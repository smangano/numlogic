(* Generate the notebook without launching the front end or embedding verdicts. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here, "OrbitEvolutionLab.wl"}]];
panel[s_, expr_] := Module[{boxes = ToBoxes[expr, StandardForm]},
  If[Head[boxes] =!= DynamicModuleBox, Print["Missing dynamic content in ", s]; Exit[1]];
  boxes = Append[boxes, Initialization :> Get[FileNameJoin[{NotebookDirectory[], "OrbitEvolutionLab.wl"}]]];
  Cell[CellGroupData[{Cell[BoxData[s],"Input"], Cell[BoxData[boxes],"Output"]}, Open]]
];
nb = Notebook[{
  Cell["Orbit Evolution Lab", "Title", FontColor -> RGBColor["#19364B"]],
  Cell["How can we recognize a useful idea before it solves a problem?", "Subtitle", FontColor -> RGBColor["#006F6D"]],
  Cell["M14    /    Can the lab recover four known proofs from scanner tables? Go to section 8 to inspect the results and try your own seeds.", "Text"],
  Cell["Keep OrbitEvolutionLab.wl beside this notebook, the snapshots and proof packets in ../examples and the experiment plans in ../protocol. Choose Evaluation > Evaluate Notebook to load the controls. Everything works offline.", "Text"],
  Cell[BoxData["Get[FileNameJoin[{NotebookDirectory[], \"OrbitEvolutionLab.wl\"}]]"],"Input", InitializationCell -> True],
  Cell["1   Try to break a claim", "Section"],
  Cell["Start with 321 at tick 4. Compare the word and its successor with the same rows for 25902. Reveal the reference to see the measurement. One counterexample refutes a claim. A finite trace alone cannot prove it for every input.", "Text"],
  panel["RediscoveryExample[]", RediscoveryExample[]],
  Cell["For 17169, compare tick 0 with tick 2. For 17262, flip the bits of each word to obtain its zero mask. The mask and the sum of zero positions can differ. For 8, the mask is 7 and the position sum is 6.", "Text"],
  Cell["2   Inspect the evidence", "Section"],
  Cell["Select a machine, then switch between cases to compare proof obligations. On a refutation, follow the recorded input from tick zero. A failed check of damaged evidence leaves the claim itself open.", "Text"],
  panel["ProofReview[]", ProofReview[]],
  Cell["The table reports the saved verdict and the time spent building and checking each case in milliseconds. Exact finite checks and Lean checks have separate labels. The notebook replays recorded transitions. The referee checks the proofs independently.", "Text"],
  Cell["3   What changes when we edit one bit?", "Section"],
  Cell["Read the input from left to right in the grid, starting with its least significant bit. Each step moves through one input word. The machine itself stays at the same tick. The first register u counts the current run. The second register v remembers the longest run so far.", "Text"],
  panel["ProgramTrace[]", ProgramTrace[]],
  Cell["Select Before and After. The outlined leaf changes which bit extends the run. In the tree, fold starts from the pair (0, 0). The if branch computes u. Then max compares v with the new u. The final v gives the score. At split, k is the delay, p the period and f the floor. The verdict concerns every input. This trace illustrates the measurement.", "Text"],
  Cell["4   Compare the search budget with the number of programs", "Section"],
  Cell["Choose a reference and a method. A slot is one timed attempt on a development machine. Compare the number of completed proposals per slot with the count of well-typed claim trees through the reference cost. Distinct trees can compute the same result.", "Text"],
  panel["CalibrationReview[]", CalibrationReview[]],
  Cell["This panel shows the first calibration run. The test needs at least one verified solution and one timeout across Reset and Inherit combined. If every slot succeeds, there is no room to improve the score. A second run with the same settings tests timing sensitivity.", "Text"],
  Cell["5   Search for proofs on 19 unresolved machines", "Section"],
  Cell["The question for each scanner is whether every nonnegative input eventually repeats a value. Each method had one slot per machine and a budget of 20 CPU seconds per slot. Choose a group and an outcome, then select a machine and method. Compare the numbers of proposals, distinct trees and distinct probe signatures.", "Text"],
  panel["DiscoveryReview[]", DiscoveryReview[]],
  Cell["A counterexample can defeat one proposal while leaving the scanner unresolved. Two different claims can also agree on all 50 probes. The search kept both eligible. A match between a dependency and an incoming helper identifies a chance to reuse it. Measuring a benefit requires a separate replay.", "Text"],
  Cell["6   Browse the roadmap", "Section"],
  Cell["M11 withholds the proof. M12 checks whether a search can produce viable candidates in budget. M13 starts with the discovery pass. M14 asks which known proofs can be generated. The separate inheritance comparison remains on hold.", "Text"],
  panel["EvolutionRoadmap[]", EvolutionRoadmap[]],
  Cell["7   Revisit the superseded M13 trial", "Section"],
  Cell["Try all six orders and switch the zero-run representative. The two versions share a search seed. Both count toward the historical budget. The original estimate assumed one pass at 30 CPU seconds per slot. Changing the controls only changes this estimate.", "Text"],
  panel["PilotBudget[]", PilotBudget[]],
  Cell["8   Recover four known proofs from their scanner tables", "Section"],
  Cell["Each control has a known proof. The lab searches from the scanner rules and saves the evidence for independent checking. Choose a scanner and move the seed slider. Compare the displayed words with the score the generated reader assigns to each one.", "Text"],
  panel["RediscoveryReview[]", RediscoveryReview[]],
  Cell["For a binary rank, look for a drop on the first step or equal values at the two specified ticks. For a price, compare totals across the indicated gap, including the final fee. The trace illustrates one input. The verdict comes from the saved all-input check. Deterministic recovery alone says nothing about the benefit of evolution or inheritance.", "Text"]
}, WindowTitle -> "Orbit Evolution Lab", WindowSize -> {940, 920}, CellContext -> Notebook,
   StyleDefinitions -> "Default.nb", LightDark -> "Light", Background -> White];
content = Block[{$ContextPath = {"System`"}},
  ToString[nb, InputForm, CharacterEncoding -> "ASCII", PageWidth -> Infinity]];
content = "(* Generated by orbit-evolution-lab/wolfram/build.wls *)\n" <>
  StringReplace[content, ", Cell[" -> ",\nCell["] <> "\n";
If[Head[ToExpression[content, InputForm]] =!= Notebook || StringContainsQ[content,here], Exit[1]];
out = OpenWrite[FileNameJoin[{here,"OrbitEvolutionLab.nb"}], CharacterEncoding -> "ASCII"];
WriteString[out,content]; Close[out];
Print["Built OrbitEvolutionLab.nb"];
