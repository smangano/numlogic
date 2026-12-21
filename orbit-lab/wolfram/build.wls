(* Regenerate the notebook and portable example. No front end required. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here, "OrbitLab.wl"}]];
sample = OrbitTrace["Pair 3729 A", BitAnd[2 #, BitXor[64 #, # + 7]] &, 504, 96];
If[!StringQ[ExportOrbitTrace[FileNameJoin[{here, "3729-a.trace.json"}], sample]], Exit[1]];

input[s_] := Cell[BoxData[s], "Input"];
(* The saved output uses the same sibling package as the editable cells. *)
live[s_, expr_] := Module[{panel = ToBoxes[expr, StandardForm]},
  If[Head[panel] =!= DynamicModuleBox, Print["Missing interactive panel"]; Exit[1]];
  panel = Append[panel, Initialization :> Get[FileNameJoin[{NotebookDirectory[], "OrbitLab.wl"}]]];
  Cell[CellGroupData[{input[s], Cell[BoxData[panel], "Output"]}, Open]]
];
cells = {
  Cell["Orbit Lab", "Title", FontColor -> RGBColor["#153248"]],
  Cell["One edit, two orbits", "Subtitle", FontColor -> RGBColor["#007C76"]],
  Cell["Select a rule, type a seed and press Return. Drag the tick slider or step one tick at a time. The orange row marks the selected state. For wide numbers, switch between the low and high bits of the visible rows. Save trace exports all the states.", "Text"],
  Cell["Keep OrbitLab.wl and ProofSelection.wl beside this notebook. Enable dynamic content for this trusted notebook or choose Evaluation > Evaluate Notebook to load the examples.", "Text"],
  Cell[BoxData["Get[FileNameJoin[{NotebookDirectory[], \"OrbitLab.wl\"}]]"], "Input", InitializationCell -> True],
  live["OrbitExplorer[]", OrbitExplorer[]],
  Cell["Three things to try", "Section"],
  Cell["Start at 504. Compare 3729 A and 3729 B. In A, six consecutive ones move one position to the left at each tick. In B, replacing one XOR with addition makes the output zero.", "Item"],
  Cell["Choose 15043. The start returns at tick 8. A repeated state in a deterministic machine fixes its entire future.", "Item"],
  Cell["Choose 5638. Compare tick 64 with tick 86. A long wait to fall below the seed is not a proof of escape.", "Item"],
  Cell["Run a Python rule", "Section"],
  Cell["Select any of the six examples to load its seed, or open a rule file. Enter the number of steps and click Run Python. The default limits are 4,096 steps and 8,192 bits per state. Moving the slider reuses the trace. The local explorer above and the saved trace below work without Python.", "Text"],
  live["OrbitRunner[]", OrbitRunner[]],
  Cell["Analyze a run", "Section"],
  Cell["Click Analyze with rule 5638 and seed 1008. Did the orbit fall strictly below its seed by tick 64? The answer stays No even though the first descent occurs at tick 86. Use Deadline 64 and Descent 86 to inspect those two states.", "Text"],
  live["OrbitAnalyzer[]", OrbitAnalyzer[]],
  Cell["Select 15043 and click Analyze. The orbit repeats at tick 8. Jump between Entry and Repeat to check the identical values.", "Item"],
  Cell["Select 3729 A, set Bit limit to 10 and click Analyze. The first over-budget state is 2016 at tick 2, so tick 64 is undecided. Change Deadline to 1 and rerun. The same cutoff now comes after a fully observed miss.", "Item"],
  Cell["Compare neighboring rules", "Section"],
  Cell["Click Compare. The two rules differ by one edit. Each has 32 ticks to fall below each seed from 2 through 511. Which seed first separates the rules? Try 8 bits and Compare again to remove all nine-bit starts.", "Text"],
  live["OrbitComparer[]", OrbitComparer[]],
  Cell["Return to 9 bits and Compare. At tick 1, rule A reaches 1008 and B reaches zero. Step forward. B has already stopped, so it has no state at tick 2. Click End and switch to High bits to find the moving block in A. Both grids always show the same bit positions.", "Item"],
  Cell["To look beyond a missed deadline, select pair 5638 and 12 bits. Set Deadline to 64, Horizon to 96 and Focus seed to 1008. Compare and jump from Deadline 64 to Descent 86. The focus changes which traces you see. The test still covers every seed from 2 through 4095.", "Item"],
  Cell["Open a saved pair", "Section"],
  Cell["Click Open example to read the saved 3729 comparison. Choose export opens another pair from a JSON file. This viewer works offline, even without Python or the original database.", "Text"],
  live["OrbitExportViewer[]", OrbitExportViewer[]],
  Cell["At Horizon 96, the left rule has reached 504 times 2^96. Jump back to Deadline 32 to see where it missed the test. Click Start to see both rules at 504, then Descent 1 to see the right rule reach zero.", "Item"],
  Cell["Browse the historical replay", "Section"],
  Cell["Click Open history. Of 20,000 eligible pairs, 80 split at the larger cutoff. The 24 probe seeds flagged 59 of those hits and two false positives. Filter the saved pairs without Python or a database.", "Text"],
  live["OrbitHistoryViewer[]", OrbitHistoryViewer[]],
  Cell["Choose Follow-up and pair 3729. The earliest miss is 504. This comparison preserves the original edit order. The parent B on the left reaches zero at tick 1. The child A on the right doubles through tick 32. Its continued growth follows from a separate argument.", "Item"],
  Cell["Try False positives. For each of these two pairs, the probes found a miss on just one side. Testing every seed from 2 through 4095 revealed misses on both sides. Choose summary opens a fresh quick or full replay file.", "Item"],
  Cell["Explore observer measurements", "Section"],
  Cell["Open Small orbits or Larger probes. Each point represents one member of a pair. The galleries combine a random sample with high scores for that access level, so the mix of points does not estimate frequencies. Click a point to open its recorded trace. Click again to cycle through members at the same position.", "Text"],
  live["OrbitObserver[]", OrbitObserver[]],
  Cell["Use the menus to change axes or compare Left and Right. Playback opens at the first peak in the selected trace. A small start can lead to a large state. Expand Charged starts to see every seed included in the summaries.", "Item"],
  Cell["Changes at tick 1 counts pairs of starts differing in one bit that yield different next states. Merged pairs have the same state by tick 32. Max descent is 33 when at least one start never fell below itself during the 32 ticks.", "Item"],
  Cell["Review outcomes after scoring", "Section"],
  Cell["Open this separate view only when you want to see the historical pair numbers, edit families and outcomes. Match a case by its 16-character ID. The table compares the four methods across the same full pool. The larger probes can query starts beyond the small cutoff.", "Text"],
  live["OrbitOutcomes[]", OrbitOutcomes[]],
  Cell["Inspect a witness", "Section"],
  Cell["Click Open witness for pair 15043. Compare the first and last rows. From 187735 at tick 7 the rule returns to 1466, the initial seed. The eight distinct states fix the period. Choose witness opens a witness.json file from the Python driver.", "Text"],
  live["OrbitWitnessViewer[]", OrbitWitnessViewer[]],
  Cell["Choose 16813, click Open witness and compare the two traces for rule A. The first seed descends at tick 33. A different seed still misses the 64-tick deadline. The sweep table covers every start from 2 through 4095.", "Item"],
  Cell["Try 3729 and 3533. Both cross the bit limit. Read the separate growth arguments beneath the charts. Python checks that the first pattern doubles at every step and that the second gains four ones. An older 3533 record can show the original written argument.", "Item"],
  Cell["The following cells produce a fixed report without any controls. For a different trace give OrbitWitnessView a second argument, starting at 1.", "Text"],
  input["witness = ImportOrbitWitness[FileNameJoin[{NotebookDirectory[], \"witnesses\", \"5638.json\"}]];"],
  input["OrbitWitnessView[witness]"],
  Cell["Choose a proof search", "Section"],
  Cell["The scanners 315 and 321 agree on every state transition. In state 0 on input 1 they emit different bits. Start with seed 21. Read the columns from right to left, through the two zero bits at the end. The scanners produce 32 and 42.", "Text"],
  live["OrbitScanPair[]", OrbitScanPair[]],
  Cell["Try width 6 without moving the seed slider. The extra zero leaves both outputs unchanged. Now set the seed to 53 to turn the new bit on. Does it always matter? Try 5 and 37 at this width. Use the tick slider to follow each orbit well beyond the initial width.", "Item"],
  Cell["B shows the circuit at one width, G compares the two ways of extending an input, and O follows the integer orbits. These examples illustrate what a classifier can observe. They never enter its test score.", "Item"],
  Cell["Read a local M10 run", "Subsection"],
  Cell["Click Open M10 example for the saved development run, or choose another run folder. C corrects word length using a final state. P assigns weights to bit patterns. Each score estimates whether that search returns a checked proof in time. Both scores can be high, or both low.", "Text"],
  live["OrbitProofViewer[]", OrbitProofViewer[]],
  Cell["Reveal outcomes opens report.json. It also works when a run has no predictions. Compare the two attempts for one scanner with the counts across the entire run. A timeout leaves the remaining proof candidates undecided.", "Item"],
  Cell["Compare First hits with Proved. The first column counts proofs obtained with the initial choice. The second includes proofs obtained by switching methods with the remaining time.", "Item"],
  Cell["Read a saved trace", "Section"],
  Cell["Tick zero is the first entry. States in the file are decimal strings, so even the last value below comes back as an exact integer.", "Text"],
  input["saved = ImportOrbitTrace[FileNameJoin[{NotebookDirectory[], \"3729-a.trace.json\"}]];"],
  input["{First[saved[\"States\"]], Last[saved[\"States\"]], Last[saved[\"States\"]] == 504*2^96}"],
  input["OrbitView[saved, 8]"],
  Cell["Check Python against Wolfram", "Subsection"],
  Cell["This optional cell runs the 3729 A rule from the project directory. True means that all 97 states, including the seed, match the saved Wolfram trace. If Python is unavailable, the other sections still work.", "Text"],
  Cell[BoxData["driverTrace = RunOrbitTrace[\"examples/3729-a.json\", 504, 96];\nIf[FailureQ[driverTrace], driverTrace, driverTrace[\"States\"] === saved[\"States\"]]"],
    "Input", CellTags -> "PythonDriver"],
  Cell["To inspect a different JSON file, use this button. A file contains values and a label. It never supplies an executable step function.", "Text"],
  input["Button[\"Open trace...\", Module[{path = SystemDialogInput[\"FileOpen\"], t}, If[StringQ[path], t = ImportOrbitTrace[path]; If[FailureQ[t], Print[t], Print[OrbitView[t]]]]], Method -> \"Queued\"]"],
  Cell["Use your own function", "Section"],
  Cell["Edit the step function or the starting value. You can also supply a list of integers computed in another notebook with OrbitTrace[\"My rule\", states].", "Text"],
  input["step[x_] := If[EvenQ[x], Quotient[x, 2], Quotient[3 x + 1, 2]]"],
  input["mine = OrbitTrace[\"Shortcut Collatz\", step, 27, 96];"],
  input["OrbitView[mine, 59]"],
  Cell["OrbitFrame returns a fixed view for a report. The vertical axis of the line chart measures bit length. Each row of the bit picture represents one tick, with the less significant bits on the right.", "Text"],
  input["OrbitFrame[mine, 59, \"Low\"]"]
};
nb = Notebook[cells, WindowTitle -> "Orbit Lab", WindowSize -> {960, 920},
  CellContext -> Notebook, StyleDefinitions -> "Default.nb", LightDark -> "Light", Background -> White];
content = Block[{$ContextPath = {"System`"}},
  ToString[nb, InputForm, CharacterEncoding -> "ASCII", PageWidth -> Infinity]];
(* Split only at cell boundaries, without changing the boxes. *)
content = "(* Generated by orbit-lab/wolfram/build.wls *)\n" <>
  StringReplace[content, ", Cell[" -> ",\nCell["] <> "\n";
If[Head[ToExpression[content, InputForm]] =!= Notebook, Exit[1]];
stream = OpenWrite[FileNameJoin[{here, "OrbitLab.nb"}], CharacterEncoding -> "ASCII"];
WriteString[stream, content]; Close[stream];
Print["Built OrbitLab.nb and 3729-a.trace.json."];
