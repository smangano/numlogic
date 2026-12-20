(* Wolfram Notebook interface for exact Orbit Lab traces. *)
BeginPackage["OrbitLab`"];

OrbitTrace::usage = "OrbitTrace[name, states] wraps exact nonnegative states starting at tick zero. OrbitTrace[name, step, seed, ticks] computes a local example.";
ImportOrbitTrace::usage = "ImportOrbitTrace[path] reads an orbit-lab.trace.v1 JSON file into an association.";
RunOrbitTrace::usage = "RunOrbitTrace[file, seed, steps] runs a Python rule from the Orbit Lab directory. Options include PythonExecutable, MaxSteps and MaxBits.";
OrbitRunner::usage = "OrbitRunner[] gives notebook controls for running a Python rule and viewing the result. It accepts the same options as RunOrbitTrace.";
RunOrbitAnalysis::usage = "RunOrbitAnalysis[file, seed, deadline] checks for descent by the inclusive deadline. Set the Horizon option to observe later events.";
OrbitAnalysisView::usage = "OrbitAnalysisView[report] displays a deadline answer and lets you jump to recorded events.";
OrbitAnalyzer::usage = "OrbitAnalyzer[] gives notebook controls for analyzing one Python rule and seed.";
RunOrbitComparison::usage = "RunOrbitComparison[parentFile, childFile, cutoff, deadline] compares two neighboring rules on seeds from 2 through cutoff - 1. Use FocusSeed and Horizon to control playback.";
OrbitComparisonView::usage = "OrbitComparisonView[report] shows a finite comparison and plays both focused traces with one tick and bit window.";
OrbitComparer::usage = "OrbitComparer[] gives notebook controls for comparing the five example pairs.";
ImportOrbitExport::usage = "ImportOrbitExport[path] reads an orbit-lab.export.v1 pair and returns Manifest, Index, Baseline, Hit and Comparison without rerunning the rules.";
OrbitExportViewer::usage = "OrbitExportViewer[] opens a saved pair for offline playback. No Python or database required.";
ImportOrbitHistory::usage = "ImportOrbitHistory[path] reads an orbit-lab.historical.v1 summary with a Manifest, Counts, Quick screen and Pairs keyed by historical pair number.";
OrbitHistoryViewer::usage = "OrbitHistoryViewer[] filters a saved historical replay and plays the focused traces without running Python.";
ExportOrbitTrace::usage = "ExportOrbitTrace[path, trace] writes a portable JSON trace with exact decimal strings.";
OrbitFrame::usage = "OrbitFrame[trace, tick, side] draws the trace at one tick. Use Low or High as a string to choose the bit window.";
OrbitView::usage = "OrbitView[trace] opens interactive playback of a trace.";
OrbitExplorer::usage = "OrbitExplorer[] lets you change the rule, seed and number of steps in the reference examples.";

Begin["`Private`"];

format = "orbit-lab.trace.v1";
packageDir = DirectoryName[ExpandFileName[$InputFileName]];
projectDir = DirectoryName[packageDir];
bad[why_] := Failure["OrbitTrace", <|"MessageTemplate" -> why|>];
natural[n_] := IntegerQ[n] && n >= 0;
(* IntegerLength[0, 2] is zero. The display represents zero by its one digit. *)
bitWidth[n_] := Max[1, IntegerLength[n, 2]];
decimal[s_] := StringQ[s] && StringMatchQ[s, RegularExpression["0|[1-9][0-9]*"]];
valid[t_] := AssociationQ[t] && StringQ[t["Rule"]] && StringLength[t["Rule"]] > 0 &&
  ListQ[t["States"]] && Length[t["States"]] > 0 && AllTrue[t["States"], natural];

OrbitTrace[name_String, values_List] := With[{t = <|"Rule" -> name, "States" -> values|>},
  If[valid[t], t, bad["Supply a rule name and at least one nonnegative integer state."]]];
OrbitTrace[name_String, step_, seed_?natural, ticks_?natural] := Catch[
  OrbitTrace[name, NestList[Function[x, With[{y = step[x]},
    If[natural[y], y, Throw[bad["The step returned an invalid state."], invalidStep]]]],
    seed, ticks]], invalidStep];
OrbitTrace[___] := bad["Use a name and states, or a name, step function, nonnegative seed and tick count."];

decodeTrace[data_] := Module[{digits},
  If[!AssociationQ[data] || data["format"] =!= format || !StringQ[data["rule"]],
    Return[bad["Expected an Orbit Lab trace in format orbit-lab.trace.v1."]]];
  digits = data["states"];
  If[!ListQ[digits] || !AllTrue[digits, decimal],
    Return[bad["Each state must be a decimal string without a sign or extra leading zeros."]]];
  OrbitTrace[data["rule"], FromDigits /@ digits]
];

ImportOrbitTrace[path_String] := decodeTrace[Quiet[Check[Import[path, "RawJSON"], $Failed]]];

runDriver[command_, files_List, seed_, steps_, python_, maxSteps_, maxBits_, args_] := Module[{response},
  If[!AllTrue[Prepend[files, python], StringQ[#] && # != "" &],
    Return[bad["Supply a Python executable and nonempty rule paths."]]];
  If[!natural[maxSteps] || !natural[maxBits] || maxBits == 0,
    Return[bad["MaxSteps must be a nonnegative integer and MaxBits a positive integer."]]];
  If[steps > maxSteps,
    Return[bad["The requested step count exceeds MaxSteps (" <> IntegerString[maxSteps] <> ")."]]];
  (* In an analysis, an over-budget seed is itself a recorded stop at tick zero. *)
  If[command == "trace" && bitWidth[seed] > maxBits,
    Return[bad["The seed exceeds MaxBits (" <> IntegerString[maxBits] <> ")."]]];
  If[!FileExistsQ[FileNameJoin[{projectDir, "orbitlab", "__main__.py"}]],
    Return[bad["The Python driver is missing. Keep the wolfram folder inside orbit-lab."]]];
  response = Quiet[RunProcess[Join[
    {python, "-B", "-m", "orbitlab", command},
    If[command == "compare", {}, {"--seed", IntegerString[seed]}],
    If[command == "trace", {}, {"--max-steps", IntegerString[maxSteps]}],
    args, {"--max-bits", IntegerString[maxBits], "--"}, files],
    All, ProcessDirectory -> projectDir]];
  If[!AssociationQ[response],
    Return[bad["Could not start " <> python <> ". Check the PythonExecutable option."]]];
  If[response["ExitCode"] =!= 0,
    Return[Failure["OrbitDriver", <|"MessageTemplate" -> "Python exited with code `1`. `2`",
      "MessageParameters" -> {response["ExitCode"], StringTrim[response["StandardError"]]},
      "ExitCode" -> response["ExitCode"], "StandardError" -> response["StandardError"]|>]]];
  Quiet[Check[ImportString[response["StandardOutput"], "RawJSON"], bad["Invalid Python output."]]]
];

Options[RunOrbitTrace] = {"PythonExecutable" -> "python3", "MaxSteps" -> 4096, "MaxBits" -> 8192};
RunOrbitTrace[file_String, seed_?natural, steps_?natural, OptionsPattern[]] := Module[{data, trace},
  data = runDriver["trace", {file}, seed, steps, OptionValue["PythonExecutable"],
    OptionValue["MaxSteps"], OptionValue["MaxBits"], {"--steps", IntegerString[steps]}];
  If[FailureQ[data], Return[data]];
  trace = decodeTrace[data];
  If[FailureQ[trace], Return[trace]];
  If[Length[trace["States"]] =!= steps + 1 || First[trace["States"]] =!= seed,
    Return[bad["The driver returned a different seed or number of ticks."]]];
  trace
];
RunOrbitTrace[___] := bad["Supply a rule file, a nonnegative integer seed and a nonnegative tick count."];

(* Check the report against its observed prefix. Never extend a stopped trace to a deadline. *)
validAnalysis[a_] := Module[{states, seed, last, tick, before, d, h, bits, reason, w},
  If[!AssociationQ[a] || !valid[a["Trace"]], Return[False]];
  states = a["Trace"]["States"]; seed = First[states]; last = Last[states];
  tick = Length[states] - 1; before = Most[states];
  d = a["Deadline"]; h = a["Horizon"]; bits = a["MaxBits"];
  If[!AllTrue[{d, h, bits}, natural] || d > h || bits < 1 || tick > h || a["Ticks"] =!= tick ||
     Length[DeleteDuplicates[before]] =!= tick ||
     !AllTrue[before, # >= seed && bitWidth[#] <= bits &], Return[False]];
  reason = a["StopReason"]; w = a["Witness"];
  If[a["Answer"] =!= Which[reason === "descent" && tick <= d, "yes",
       reason === "bit_limit" && tick < d, "unknown", True, "no"], Return[False]];
  If[reason === "bit_limit", Return[w === None && bitWidth[last] > bits]];
  If[bitWidth[last] > bits, Return[False]];
  If[reason === "horizon", Return[w === None && tick == h && last >= seed && FreeQ[before, last]]];
  AssociationQ[w] && w["Tick"] === tick && w["Value"] === last && w["Kind"] === reason &&
    Switch[reason,
      "descent", last < seed,
      "repetition", natural[w["EntryTick"]] && w["EntryTick"] < tick &&
        w["Period"] === tick - w["EntryTick"] && states[[w["EntryTick"] + 1]] === last,
      _, False]
];

decodeAnalysis[data_, seed_, d_, h_, bits_] := Module[{trace, w, a},
  If[!AssociationQ[data] || data["format"] =!= "orbit-lab.analysis.v1" ||
     Lookup[data, {"seed", "deadline", "horizon", "max_bits"}] =!= {IntegerString[seed], d, h, bits},
    Return[bad["Expected an analysis with the requested seed and limits."]]];
  trace = decodeTrace[data["trace"]];
  If[FailureQ[trace] || trace["Rule"] =!= data["rule"] || First[trace["States"]] =!= seed ||
     IntegerString[Last[trace["States"]]] =!= data["last_state"],
    Return[bad["The analysis and its trace disagree."]]];
  w = data["witness"];
  If[w =!= Null && (!AssociationQ[w] || !decimal[w["value"]]),
    Return[bad["Invalid analysis witness."]]];
  a = <|"Trace" -> trace, "Deadline" -> d, "Horizon" -> h, "MaxBits" -> bits,
    "Ticks" -> data["ticks"], "Answer" -> data["answer"], "StopReason" -> data["stop_reason"],
    "Witness" -> If[w === Null, None,
      Join[<|"Kind" -> w["kind"], "Tick" -> w["tick"], "Value" -> FromDigits[w["value"]]|>,
        If[w["kind"] === "repetition", <|"EntryTick" -> w["entry_tick"], "Period" -> w["period"]|>, <||>]]]|>;
  If[validAnalysis[a], a, bad["The deadline answer or stop event disagrees with the trace."]]
];

Options[RunOrbitAnalysis] = Append[Options[RunOrbitTrace], "Horizon" -> Automatic];
RunOrbitAnalysis[file_String, seed_?natural, d_?natural, OptionsPattern[]] := Module[
  {h = Replace[OptionValue["Horizon"], Automatic -> d], bits = OptionValue["MaxBits"], data},
  If[!natural[h] || h < d, Return[bad["The horizon must be an integer at least as large as the deadline."]]];
  data = runDriver["analyze", {file}, seed, h, OptionValue["PythonExecutable"],
    OptionValue["MaxSteps"], bits, {"--deadline", IntegerString[d], "--horizon", IntegerString[h], "--include-trace"}];
  If[FailureQ[data], data, decodeAnalysis[data, seed, d, h, bits]]
];
RunOrbitAnalysis[___] := bad["Supply a rule file, a nonnegative integer seed and a nonnegative deadline."];

(* A capped list contains the earliest events of its kind. A later focus can be
   absent from the list only if at least one event of that kind was omitted. *)
focusAnswer[answer_, seed_, misses_, unknowns_, counts_, passed_] := Which[
  MemberQ[misses, seed], answer === "no",
  MemberQ[unknowns, seed], answer === "unknown",
  answer === "no", counts[[1]] > Length[misses] && seed > Last[misses],
  answer === "unknown", counts[[2]] > Length[unknowns] && seed > Last[unknowns],
  True, answer === "yes" && passed > 0];

validSide[s_, a_, c_, seed_, cap_] := Module[{groups, counts, seeds, misses, unknowns, first, minimum},
  If[!AssociationQ[s] || s["rule"] =!= a["Trace"]["Rule"] || s["tested"] =!= c - 2, Return[False]];
  groups = Lookup[s, {"misses", "unknowns"}];
  counts = Lookup[s, {"miss_count", "unknown_count"}];
  If[!AllTrue[counts, natural] || Total[counts] > c - 2 || !AllTrue[groups, ListQ] ||
     (Length /@ groups) =!= If[cap === Null, counts, Min[cap, #] & /@ counts] ||
     !AllTrue[Join @@ groups, AssociationQ] ||
     !AllTrue[First[groups], #["answer"] === "no" &] ||
     !AllTrue[Last[groups], #["answer"] === "unknown" &], Return[False]];
  seeds = Map[#["seed"] &, groups, {2}];
  If[!AllTrue[Join @@ seeds, decimal], Return[False]];
  {misses, unknowns} = Map[FromDigits, seeds, {2}];
  first = If[misses === {}, Null, First[misses]];
  minimum = If[unknowns === {} || (first =!= Null && first < First[unknowns]), first, Null];
  OrderedQ[misses] && OrderedQ[unknowns] && DuplicateFreeQ[Join[misses, unknowns]] &&
    AllTrue[Join[misses, unknowns], 2 <= # < c &] &&
    s["passed"] === c - 2 - Total[counts] &&
    s["status"] === Which[misses =!= {}, "fail", unknowns =!= {}, "unknown", True, "pass"] &&
    s["first_failure"] === If[first === Null, Null, IntegerString[first]] &&
    s["minimum_failure"] === If[minimum === Null, Null, IntegerString[minimum]] &&
    s["minimum_width"] === If[minimum === Null, Null, bitWidth[minimum]] &&
    focusAnswer[a["Answer"], seed, misses, unknowns, counts, s["passed"]]
];

(* Convert zero-based JSON token indices to Wolfram positions before checking the edit. *)
validEdit[pair_, names_] := Module[{rules, edit, path, before, after, a, b},
  rules = Lookup[pair, {"parent", "child"}]; edit = pair["edit"];
  If[pair["format"] =!= "orbit-lab.pair.v1" || !AllTrue[rules, AssociationQ] ||
    Lookup[rules, "name"] =!= names || !AssociationQ[edit], Return[False]];
  {path, before, after} = Lookup[edit, {"path", "before", "after"}];
  If[!ListQ[path] || !AllTrue[path, MemberQ[{0, 1, 2}, #] &] || before === after ||
     !Switch[edit["kind"],
       "operator" | "shift_direction", StringQ[before] && StringQ[after],
       "shift_amount" | "literal", natural[before] && natural[after],
       _, False], Return[False]];
  {a, b} = Lookup[rules, "expr"];
  If[path === {}, Return[a === before && b === after]];
  Quiet[Extract[a, path + 1] === before && ReplacePart[a, (path + 1) -> after] === b]
];

outcome[status_] := Which[MemberQ[status, "unknown"], "inconclusive",
  SameQ @@ status, "both_" <> First[status], True, "one_pass"];

validComparison[r_] := Module[{c, d, h, bits, seed, status, bound, limit, cap, stopped},
  If[!AssociationQ[r] || !AssociationQ[r["Pair"]] || !AssociationQ[r["Focus"]], Return[False]];
  {c, d, h, bits, seed} = Lookup[r, {"Cutoff", "Deadline", "Horizon", "MaxBits", "Seed"}];
  {cap, stopped} = Lookup[r, {"EvidenceLimit", "BaselineOnly"}];
  If[!BooleanQ[stopped] || (cap =!= Null && !(natural[cap] && cap > 0)), Return[False]];
  If[!AllTrue[{c, d, h, bits, seed}, natural] || !(2 <= seed < c) || d > h || bits < 1,
    Return[False]];
  (* The one-step check starts at input 0 and stops before an over-budget input. *)
  limit = Which[h == 0, 0, bitWidth[c - 1] <= bits, c, True, 2^bits];
  bound = r["SameValuesBelow"];
  If[!natural[bound] || bound > limit || r["FirstDifferentInput"] =!= If[bound < limit, bound, None],
    Return[False]];
  If[!AllTrue[{"Parent", "Child"}, Function[role, With[{a = r["Focus"][role]},
    validAnalysis[a] && First[a["Trace"]["States"]] === seed &&
      Lookup[a, {"Deadline", "Horizon", "MaxBits"}] === {d, h, bits} &&
      validSide[r[role], a, c, seed, cap]]]], Return[False]];
  status = {r["Parent"]["status"], r["Child"]["status"]};
  validEdit[r["Pair"], {r["Parent"]["rule"], r["Child"]["rule"]}] &&
    If[stopped, MemberQ[status, "fail"] && r["Outcome"] === "not_tested", r["Outcome"] === outcome[status]]
];

decodeComparison[data_, c_, d_, h_, bits_, focus_, cap_:Null, stopped_:False] := Module[{seed, first, runs, r},
  If[!AssociationQ[data] || data["evidence_limit"] =!= cap ||
     data["format"] =!= Which[stopped, "orbit-lab.baseline.v1", cap =!= Null,
       "orbit-lab.comparison-summary.v1", True, "orbit-lab.comparison.v1"] ||
     Lookup[data, {"cutoff", "deadline", "horizon", "max_bits"}] =!= {c, d, h, bits} ||
     !AssociationQ[data["focus"]] || !AssociationQ[data["focus"]["parent"]] ||
     !decimal[data["focus"]["parent"]["seed"]],
    Return[bad["Expected a comparison with the requested cutoff and limits."]]];
  seed = FromDigits[data["focus"]["parent"]["seed"]];
  If[focus =!= Automatic && seed =!= focus, Return[bad["Unexpected focus seed."]]];
  first = data["first_different_input"];
  If[first =!= Null && !decimal[first], Return[bad["Invalid first differing input."]]];
  runs = decodeAnalysis[#, seed, d, h, bits] & /@ Lookup[data["focus"], {"parent", "child"}];
  r = <|"Cutoff" -> c, "Deadline" -> d, "Horizon" -> h, "MaxBits" -> bits, "Seed" -> seed,
    "EvidenceLimit" -> cap, "BaselineOnly" -> stopped,
    "SameValuesBelow" -> data["same_values_below"],
    "FirstDifferentInput" -> If[first === Null, None, FromDigits[first]],
    "Outcome" -> data["outcome"], "Pair" -> data["pair"], "Parent" -> data["parent"],
    "Child" -> data["child"], "Focus" -> AssociationThread[{"Parent", "Child"}, runs]|>;
  If[validComparison[r], r, bad["The pair, coverage or focused traces are inconsistent."]]
];

Options[RunOrbitComparison] = Join[Options[RunOrbitAnalysis], {"FocusSeed" -> Automatic, "MaxCutoff" -> 4096}];
RunOrbitComparison[parent_String, child_String, c_?natural, d_?natural, OptionsPattern[]] := Module[
  {h = Replace[OptionValue["Horizon"], Automatic -> d], bits = OptionValue["MaxBits"],
   limit = OptionValue["MaxCutoff"], seed = OptionValue["FocusSeed"], data},
  If[!natural[limit] || c < 3 || c > limit, Return[bad["Use a cutoff from 3 through MaxCutoff."]]];
  If[!natural[h] || h < d, Return[bad["The horizon must be an integer at least as large as the deadline."]]];
  If[seed =!= Automatic && (!natural[seed] || !(2 <= seed < c)),
    Return[bad["Choose a focus seed from 2 through cutoff minus one, or leave it blank."]]];
  data = runDriver["compare", {parent, child}, seed, h, OptionValue["PythonExecutable"],
    OptionValue["MaxSteps"], bits, Join[{"--cutoff", IntegerString[c], "--deadline", IntegerString[d],
      "--horizon", IntegerString[h]}, If[seed === Automatic, {}, {"--focus-seed", IntegerString[seed]}]]];
  If[FailureQ[data], data, decodeComparison[data, c, d, h, bits, seed]]
];
RunOrbitComparison[___] := bad["Supply two rule files, a cutoff and a nonnegative deadline."];

(* The earliest event in each list suffices to recover the small-cutoff result. *)
firstSeed[events_] := If[events === {}, Infinity, FromDigits[First[events]["seed"]]];
validBaseline[data_, small_, stop_, stopped_] := Module[{base = data["baseline"], status, hit},
  If[small === Null, Return[base === Null && data["hit"] === Null]];
  If[!AssociationQ[base], Return[False]];
  status = (Which[firstSeed[#["misses"]] < small, "fail",
    firstSeed[#["unknowns"]] < small, "unknown", True, "pass"] &) /@ Lookup[data, {"parent", "child"}];
  hit = Which[MemberQ[status, "fail"] || MemberQ[{"both_pass", "both_fail"}, data["outcome"]], False,
    MemberQ[{outcome[status], data["outcome"]}, "inconclusive"], Null, True, True];
  stopped === (stop && MemberQ[status, "fail"]) &&
    base["cutoff"] === small && Lookup[base, {"parent", "child"}] === status &&
    base["outcome"] === outcome[status] && data["hit"] === hit
];

(* Compare a focused miss or unknown with its copy in the sweep. JSON object order
   is immaterial, including in the nested witness. *)
orderedEvent[event_] := KeySort[If[AssociationQ[#], KeySort[#], #] & /@ event];
validFocus[data_, seed_, requested_] := Module[{sides, first, chosen},
  sides = Lookup[data, {"parent", "child"}];
  first[key_] := Min[firstSeed[#[key]] & /@ sides];
  chosen = If[requested =!= Null, requested, Which[first["misses"] < Infinity, first["misses"],
    first["unknowns"] < Infinity, first["unknowns"], True, 2]];
  (* validSide already checked whether the focused event must be in a list. *)
  chosen === seed && AllTrue[{"parent", "child"}, Function[role, With[{a = data["focus"][role]},
    a["answer"] === "yes" || AllTrue[data[role][If[a["answer"] === "no", "misses", "unknowns"]],
      #["seed"] =!= a["seed"] || orderedEvent[#] === orderedEvent[KeyDrop[a, "trace"]] &]]]]
];

(* Check provenance fields as data. The Python replay command verifies the digest and computation. *)
digestField[s_] := StringQ[s] && StringMatchQ[s, RegularExpression["[a-f0-9]{64}"]];
validSource[m_, pair_] := Module[{source = m["source"], streams = m["streams"], config},
  Switch[source["kind"],
    "supplied", m["count"] === 1 && streams === Null &&
      AllTrue[{"parent", "child"}, Function[role,
        AssociationQ[source[role]] && KeySort[source[role]] === KeySort[pair[role]]]],
    "generated", config = source["config"];
      AssociationQ[config] && config["format"] === "orbit-lab.generator.v1" &&
      AssociationQ[streams] && streams["scheme"] === "orbit-lab.indexed.v1" &&
      Lookup[streams, {"parent", "edit", "observe"}] === Lookup[config, {"seed", "edit_seed", "observation_seed"}],
    _, False]
];

decodeExport[doc_] := Module[{m, i, b, data, c, d, h, bits, steps, seeds, r, small, cap, stop, stopped},
  If[!AssociationQ[doc] || doc["format"] =!= "orbit-lab.export.v1" || !digestField[doc["sha256"]],
    Return[bad["Open a pair exported by Orbit Lab in format orbit-lab.export.v1."]]];
  {m, i, data} = Lookup[doc, {"manifest", "index", "comparison"}];
  If[!AssociationQ[m] || m["format"] =!= "orbit-lab.manifest.v1" ||
     m["grammar"] =!= "orbit-lab.rule.v1" || m["evaluator"] =!= "orbit-lab.comparison.v1" ||
     !StringQ[m["interpreter"]] || !AssociationQ[m["code"]] || !digestField[m["code"]["source_sha256"]] ||
     !natural[m["batch_size"]] || m["batch_size"] == 0 ||
     !natural[i] || !natural[m["count"]] || i >= m["count"] || !AssociationQ[data] ||
     !AssociationQ[m["budgets"]] || !AssociationQ[m["source"]],
    Return[bad["Check the manifest, proposal index and comparison record."]]];
  b = m["budgets"];
  {c, d, h, bits, steps, seeds} = Lookup[b, {"cutoff", "deadline", "horizon", "max_bits", "max_steps", "max_seeds"}];
  If[!AllTrue[{c, d, h, bits, steps, seeds}, natural] || h > steps || c - 2 > seeds ||
     m["seed_range"] =!= {2, c}, Return[bad["The saved budgets or seed range are inconsistent."]]];
  small = b["small_cutoff"];
  cap = Lookup[b, "evidence_limit", Null]; stop = Lookup[b, "stop_on_reject", False];
  stopped = data["format"] === "orbit-lab.baseline.v1";
  If[KeyExistsQ[b, "evidence_limit"] =!= KeyExistsQ[b, "stop_on_reject"] ||
     !BooleanQ[stop] || (stopped && !stop) || (stop && small === Null) ||
     (small =!= Null && !(natural[small] && 3 <= small < c)) ||
     (stop && b["focus_seed"] =!= Null && !(natural[b["focus_seed"]] && b["focus_seed"] < small)),
    Return[bad["Check the smaller cutoff, stopping policy and focus seed."]]];
  r = decodeComparison[data, If[stopped, small, c], d, h, bits, Automatic, cap, stopped];
  If[FailureQ[r], Return[r]];
  If[!validSource[m, r["Pair"]], Return[bad["The rule source disagrees with the saved pair."]]];
  If[!validFocus[data, r["Seed"], b["focus_seed"]] || !validBaseline[data, small, stop, stopped],
    Return[bad["The selected seed, baseline or hit disagrees with the comparison evidence."]]];
  <|"Manifest" -> m, "Index" -> i, "Baseline" -> data["baseline"],
    "Hit" -> data["hit"], "Comparison" -> r|>
];

ImportOrbitExport[path_String] := decodeExport[Quiet[Check[Import[path, "RawJSON"], $Failed]]];
ImportOrbitExport[___] := bad["Supply a path to a saved Orbit Lab export."];

(* Longer observations apply to all misses, while the first event and any
   separate growth argument refer only to the earliest witness. *)
validFollowup[f_, r_] := Module[{first, counts, latest, arg, n, ticks, reason, side},
  {first, counts, latest, arg} = Lookup[f, {"first", "observations", "latest_descent", "growth_argument"}];
  If[!AssociationQ[first] || !AssociationQ[counts] || first["seed"] =!= r["Seed"], Return[False]];
  side = If[r["Parent"]["status"] === "fail", "Parent", "Child"];
  n = r[side]["miss_count"];
  {ticks, reason} = Lookup[first, {"ticks", "stop_reason"}];
  If[!natural[ticks] || !(1 <= ticks <= 20000) || !KeyExistsQ[counts, reason] ||
     !AllTrue[Keys[counts], MemberQ[{"descent", "repetition", "bit_limit", "horizon"}, #] &] ||
     !AllTrue[Values[counts], natural[#] && # > 0 &] || Total[Values[counts]] =!= n ||
     If[KeyExistsQ[counts, "descent"], !natural[latest] || !(32 < latest <= 20000), latest =!= Null] ||
     (reason === "descent" && !(32 < ticks <= latest)) ||
     (reason === "repetition" && (!natural[first["period"]] || !(1 <= first["period"] <= ticks))) ||
     f["passes_1000"] =!= (f["kind"] === "delayed_descent") ||
     (f["kind"] =!= "growth" && arg =!= Null), Return[False]];
  Switch[f["kind"],
    "delayed_descent", counts["descent"] === n && 64 < latest <= 1000,
    "cycle", KeyExistsQ[counts, "repetition"],
    "growth", reason === "bit_limit" && AssociationQ[arg] && arg["seed"] === r["Seed"] &&
      StringQ[arg["source"]] && StringLength[arg["source"]] > 0,
    _, False]
];

(* The historical summary stores hits and false positives. Both rules passed the
   small test. A false positive has a probe split but both rules fail at 4096. *)
decodeHistoricalPair[row_] := Module[{data, hit, flagged, probed, persists, fixed, follow, r},
  {data, hit, flagged, probed, persists, fixed, follow} =
    Lookup[row, {"comparison", "hit", "flagged", "probed", "persists_64", "fixed", "followup"}];
  If[!BooleanQ[hit] || !BooleanQ[flagged] || !(hit || flagged) ||
     !MatchQ[probed, {_?BooleanQ, _?BooleanQ}] || flagged =!= Xor @@ probed ||
     If[hit, !BooleanQ[persists] || !BooleanQ[fixed] || (fixed && !persists),
        persists =!= Null || fixed =!= Null] ||
     If[hit && !flagged && persists && !fixed, !AssociationQ[follow], follow =!= Null],
    Return[bad["Inconsistent historical filters or follow-up."]]];
  r = decodeComparison[data, 4096, 32, 32, 8192, Automatic, 1];
  If[FailureQ[r] || !validFocus[data, r["Seed"], Null] ||
     !validBaseline[data, 256, False, False] || data["baseline"]["outcome"] =!= "both_pass" ||
     hit =!= data["hit"] || r["Outcome"] =!= If[hit, "one_pass", "both_fail"] ||
     r["Parent"]["unknown_count"] + r["Child"]["unknown_count"] =!= 0 ||
     (First[probed] && r["Parent"]["status"] === "pass") ||
     (Last[probed] && r["Child"]["status"] === "pass") ||
     (follow =!= Null && !validFollowup[follow, r]),
    Return[bad["Inconsistent historical comparison or first witness."]]];
  <|"Proposal" -> row["proposal"], "Hit" -> hit, "Flagged" -> flagged, "Probed" -> probed, "Persists64" -> persists,
    "Fixed" -> fixed, "Followup" -> follow, "Comparison" -> r|>
];

(* Use the same filter definitions for the counters and the notebook. *)
historyFilters = <|"hits" -> (#["Hit"] &),
  "flagged_hits" -> (#["Hit"] && #["Flagged"] &), "false_positives" -> (!#["Hit"] &),
  "missed_hits" -> (!#["Flagged"] &), "persist_64" -> (!#["Flagged"] && #["Persists64"] &),
  "filtered" -> (#["Followup"] =!= Null &)|>;

decodeHistory[doc_] := Module[{m, c, q, rows, count, ids, proposals, points, pairs},
  If[!AssociationQ[doc] || doc["format"] =!= "orbit-lab.historical.v1" || doc["verified"] =!= True,
    Return[bad["Open an Orbit Lab replay in format orbit-lab.historical.v1."]]];
  {m, c, q, rows} = Lookup[doc, {"manifest", "counts", "quick", "rows"}];
  If[!AllTrue[{m, c, q, doc["followup_counts"]}, AssociationQ] ||
     !ListQ[rows] || rows === {} || !AllTrue[rows, AssociationQ] ||
     Lookup[m, {"profile", "seed", "small_cutoff", "cutoff", "deadline"}] =!= {"feedback-1219", 1219, 256, 4096, 32} ||
     Lookup[m, {"second_deadline", "long_deadline", "followup_horizon", "followup_max_bits", "development_only"}] =!=
       {64, 1000, 20000, 4000, True} ||
     !MemberQ[{"full", "quick"}, m["mode"]] || q["eligible"] =!= 128 || q["threshold"] =!= 8 ||
     !AllTrue[{c["proposals"], q["proposals"], q["hits"]}, natural] || q["proposals"] < 128 ||
     q["feasible"] =!= (q["proposals"] <= 4096 && Min[q["hits"], 128 - q["hits"]] >= q["threshold"]),
    Return[bad["Check the historical profile and feasibility screen."]]];
  count = If[m["mode"] === "quick", 128, 20000];
  ids = Lookup[rows, "number"]; proposals = Lookup[rows, "proposal"];
  (* Rejected proposal count cannot decrease between any two retained rows or screen boundaries. *)
  points = Union[Transpose[{ids, proposals}], {{0, 0}, {128, q["proposals"]}, {count, c["proposals"]}}];
  If[c["eligible"] =!= count || m["eligible_target"] =!= count ||
     !AllTrue[ids, natural] || !AllTrue[proposals, natural] ||
     First[ids] < 1 || Last[ids] > count || !OrderedQ[ids] || !DuplicateFreeQ[ids] ||
     !DuplicateFreeQ[First /@ points] || !OrderedQ[(Last[#] - First[#]) & /@ points],
    Return[bad["Check the one-based pair and proposal numbers."]]];
  pairs = AssociationThread[ids, decodeHistoricalPair /@ rows];
  If[AnyTrue[pairs, FailureQ], Return[SelectFirst[pairs, FailureQ]]];
  If[!AllTrue[Keys[historyFilters], c[#] === Length[Select[pairs, historyFilters[#]]] &] ||
     KeySort[doc["followup_counts"]] =!= KeySort[Counts[
       #["Followup"]["kind"] & /@ Values[Select[pairs, historyFilters["filtered"]]]]] ||
     q["hits"] =!= Length[Select[KeySelect[pairs, # <= 128 &], historyFilters["hits"]]],
    Return[bad["The saved pairs disagree with the reported counts."]]];
  <|"Manifest" -> m, "Counts" -> c, "Quick" -> q, "Pairs" -> pairs|>
];
ImportOrbitHistory[path_String] := decodeHistory[Quiet[Check[Import[path, "RawJSON"], $Failed]]];
ImportOrbitHistory[___] := bad["Supply a path to a historical summary."];

ExportOrbitTrace[path_String, t_] := If[valid[t],
  Quiet[Check[Export[path, <|"format" -> format, "rule" -> t["Rule"],
    "states" -> (IntegerString /@ t["States"])|>, "RawJSON"], bad["Unable to write trace."]]],
  bad["Supply a valid trace."]];

ink = RGBColor["#153248"]; teal = RGBColor["#007C76"]; amber = RGBColor["#CF5B21"];
muted = RGBColor["#496675"]; pale = RGBColor["#E1EAF0"];
label[s_, size_:12, color_:ink] := Style[s, FontFamily -> "Helvetica", FontSize -> size, FontColor -> color];
mono[s_, size_:12, color_:ink] := Style[s, FontFamily -> "Menlo", FontSize -> size, FontColor -> color];
card[body_] := Framed[body, FrameStyle -> pale, Background -> White, FrameMargins -> 14, RoundingRadius -> 5];

(* Compute shared zero-based row and bit coordinates once, even in the high window. *)
bitWindow[traces_, tick_, side_] := Module[
  {n = Max[Length /@ traces], single = Length[traces] == 1, rows, start, width, cols, offset},
  rows = Min[If[single, 13, 9], n];
  start = Clip[tick - Quotient[rows, 2], {0, n - rows}];
  width = Max[bitWidth /@ Flatten[If[start >= Length[#], {},
      #[[start + 1 ;; Min[Length[#], start + rows]]]] & /@ traces]];
  cols = Min[If[single, 32, 20], Max[12, width]];
  offset = If[side === "High", Max[0, width - cols], 0];
  {rows, start, cols, offset}
];

bitChart[states_, tick_, {rows_, start_, cols_, offset_}, size_] := Module[
  {bit, y, value, shade, measured},
  Graphics[{
    Text[label["tick", 11, muted], {-2.3, .7}],
    Table[bit = offset + cols - 1 - x;
      If[Mod[bit, 4] == 0 || x == 0 && Mod[bit, 4] >= 2,
        Text[mono[bit, 11, muted], {x + .5, .7}], Nothing], {x, 0, cols - 1}],
    Table[
      y = -r - 1; measured = start + r < Length[states];
      If[measured, value = states[[start + r + 1]]];
      shade = If[start + r == tick, amber, teal];
      {Text[mono[start + r, 12, If[start + r == tick, amber, muted]], {-2.3, y + .5}],
       If[!measured, Text[label["no state", 11, muted], {cols/2, y + .5}],
        Table[bit = offset + cols - 1 - x;
         {Which[bit >= bitWidth[value], GrayLevel[.975], BitGet[value, bit] == 1, shade, True, pale],
          Rectangle[{x + .055, y + .055}, {x + .945, y + .945}]}, {x, 0, cols - 1}]],
       If[start + r == tick, {EdgeForm[Directive[amber, AbsoluteThickness[1.3]]],
         FaceForm[None], Rectangle[{0, y}, {cols, y + 1}]}, Nothing]},
      {r, 0, rows - 1}]},
    PlotRange -> {{-3.8, cols + .2}, {-rows - .25, 1.4}},
    ImageSize -> {size, 17 (rows + 2)}, AspectRatio -> Full, Background -> White]
];

widthChart[states_, tick_, deadline_] := Module[{widths, last, top, pts, marks},
  widths = bitWidth /@ states;
  last = Length[states] - 1; top = Max[2, Max[widths]];
  pts = Transpose[{Range[0, last], widths}];
  marks = DeleteDuplicates[Round[Subdivide[0, last, 4]]];
  Graphics[{
    {pale, Line[{{0, First[widths]}, {Max[1, last], First[widths]}}]},
    If[natural[deadline] && deadline <= last && deadline != tick,
      {muted, Dashed, Line[{{deadline, 0}, {deadline, top}}]}, Nothing],
    {teal, AbsoluteThickness[2], If[last > 0, Line[pts], Nothing]},
    {amber, Line[{{tick, 0}, {tick, top}}], AbsolutePointSize[8], Point[pts[[tick + 1]]]}},
    Frame -> {{True, False}, {True, False}}, FrameStyle -> muted,
    FrameTicks -> {{DeleteDuplicates[Round[Subdivide[0, top, 3]]], None}, {marks, None}},
    PlotRange -> {{0, Max[1, last]}, {0, top}}, PlotRangePadding -> Scaled[.035],
    ImageSize -> {620, 120}, AspectRatio -> Full, Background -> White]
];

render[t_, tick_, side_, deadline_:None] := Module[{states = t["States"], v, digits, status},
  v = states[[tick + 1]]; digits = IntegerString[v];
  status = Which[tick == 0, "initial state", v < First[states], "below seed",
    v == First[states], "equal to seed", True, "above seed"];
  Column[{
    Row[{label["Tick  " <> ToString[tick], 15, amber], Spacer[20],
      label[ToString[bitWidth[v]] <> If[v <= 1, " bit", " bits"], 14], Spacer[20],
      label[status, 13, muted]}],
    Pane[mono[digits, 14], {620, 38}, Scrollbars -> {Automatic, False}],
    label["Bit length by tick", 13], widthChart[states, tick, deadline],
    label["Binary states    /    one in color, zero in gray, unused positions blank", 12, muted],
    If[bitWidth[v] > 32, label["Showing a 32-bit window. Switch between low and high bits above.", 11, muted], Nothing],
    bitChart[states, tick, bitWindow[{states}, tick, side], 620]}, Spacings -> .55]
];

OrbitFrame[t_, tick_:0, side_:"Low"] := If[
  valid[t] && natural[tick] && tick < Length[t["States"]] && MemberQ[{"Low", "High"}, side],
  card[Column[{label[t["Rule"], 16, teal], render[t, tick, side]}]],
  bad["Check the trace, tick range and bit window."]];

saveTrace[t_] := Module[{path = SystemDialogInput["FileSave", "orbit.json"], result},
  If[StringQ[path], result = ExportOrbitTrace[path, t];
    If[FailureQ[result], MessageDialog["Could not save this trace."]]]];

(* The report remains fixed. Jump buttons only move the same cursor as the slider. *)
SetAttributes[analysisSummary, HoldFirst];
analysisSummary[pos_, a_] := With[
  {d = a["Deadline"], k = a["Ticks"], w = a["Witness"], answer = a["Answer"],
   reason = a["StopReason"], seed = First[a["Trace"]["States"]]},
  Column[{
    Row[{label["Seed", 12, muted],
      If[IntegerLength[seed] <= 18, mono[IntegerString[seed]],
        Pane[mono[IntegerString[seed]], {205, 35}, Scrollbars -> {Automatic, False}]],
      Spacer[10], label["Horizon", 12, muted], mono[IntegerString[a["Horizon"]]],
      Spacer[10], label["Bit limit", 12, muted], mono[IntegerString[a["MaxBits"]]]}, Spacer[7]],
    Row[{label["Below seed by tick " <> IntegerString[d] <> "?   ", 14],
      label[ToUpperCase[answer], 14, Switch[answer, "yes", teal, "no", amber, "unknown", muted]], Spacer[20],
      label[Switch[reason,
        "descent", "First descent at tick " <> IntegerString[k],
        "repetition", "Repeat at tick " <> IntegerString[k] <> "    /    period " <> IntegerString[w["Period"]],
        "bit_limit", "Bit limit exceeded at tick " <> IntegerString[k],
        "horizon", "Observation ended at tick " <> IntegerString[k]], 14]}],
    Row[{label["Jump to   ", 12, muted],
      If[d <= k, Button["Deadline " <> IntegerString[d], pos = d], Nothing],
      If[reason === "repetition", Button["Entry " <> IntegerString[w["EntryTick"]], pos = w["EntryTick"]], Nothing],
      Button[Switch[reason, "descent", "Descent ", "repetition", "Repeat ",
        "bit_limit", "Cutoff ", "horizon", "Horizon "] <> IntegerString[k], pos = k]}, Spacer[6]]
  }, Spacings -> .55]
];

playback[t_, initial_, report_:None] := With[
  {last = Length[t["States"]] - 1, deadline = If[report === None, None, report["Deadline"]]},
    DynamicModule[{pos = Min[initial, last], side = "Low"},
      card[Column[{
        Row[{Pane[label[t["Rule"], 16, teal], 478],
          Button["Save trace...", saveTrace[t], Method -> "Queued"]}],
        If[report === None, Nothing, analysisSummary[pos, report]],
        Row[{If[last > 0, Row[{
          Button["<", pos = Max[0, pos - 1], ImageSize -> 32],
          Slider[Dynamic[pos], {0, last, 1}, ImageSize -> 230],
          Button[">", pos = Min[last, pos + 1], ImageSize -> 32],
          Spacer[10], Button["Start", pos = 0], Button["End", pos = last]}],
          label["Seed only", 12, muted]], Spacer[20],
          SetterBar[Dynamic[side], {"Low" -> "Low bits", "High" -> "High bits"}]}],
        Dynamic[render[t, pos, side, deadline], TrackedSymbols :> {pos, side}]}, Spacings -> .9]]]];

OrbitView[t_, initial_:0] := If[valid[t] && natural[initial], playback[t, initial],
  bad["Supply a trace and a nonnegative initial tick."]];

OrbitAnalysisView[a_] := If[validAnalysis[a], playback[a["Trace"], a["Ticks"], a],
  bad["Supply a valid report from RunOrbitAnalysis."]];

(* The finite test on all starts stays separate from the selected seed's playback. *)
coverage[s_] := With[{status = s["status"], first = s["first_failure"], minimum = s["minimum_failure"]},
  Pane[Column[{
    Row[{label[s["rule"], 15], Spacer[12], label[ToUpperCase[status], 14,
      Switch[status, "pass", teal, "fail", amber, "unknown", muted]]}],
    label[IntegerString[s["passed"]] <> " of " <> IntegerString[s["tested"]] <> " passed     /     " <>
      IntegerString[s["unknown_count"]] <> " unresolved", 12, muted],
    label[Which[minimum =!= Null, "Minimum miss " <> minimum <> "  (" <> IntegerString[s["minimum_width"]] <> " bits)",
      first =!= Null, "First miss " <> first <> " observed, minimum unknown",
      status === "pass", "Every seed descended by the deadline", True, "No observed miss"]]
    }, Spacings -> .45], 310]];

editLabel[edit_] := mono[StringReplace[edit["kind"], "_" -> " "] <> "   " <>
  ToString[edit["before"]] <> "  \[RightArrow]  " <> ToString[edit["after"]] <> "     at expr" <>
  StringJoin[("[" <> IntegerString[#] <> "]" &) /@ edit["path"]], 13, teal];

SetAttributes[eventButtons, HoldFirst];
eventButtons[pos_, a_] := With[{k = a["Ticks"], reason = a["StopReason"], w = a["Witness"]},
  Pane[Row[{
    label["By deadline   " <> ToUpperCase[a["Answer"]], 12, muted],
    If[reason === "repetition", Button["Entry " <> IntegerString[w["EntryTick"]], pos = w["EntryTick"]], Nothing],
    Button[Switch[reason, "descent", "Descent ", "repetition", "Repeat ",
      "bit_limit", "Cutoff ", "horizon", "Horizon "] <> IntegerString[k], pos = k]}, Spacer[6]], 310]];

comparisonFrame[traces_, tick_, side_] := With[{window = bitWindow[traces, tick, side]},
  Column[{
    Row[{label["Tick  " <> IntegerString[tick], 14, amber], Spacer[24],
      label["Bit positions  " <> IntegerString[window[[3]] + window[[4]] - 1] <> "  to  " <>
        IntegerString[window[[4]]] <> "     /     one in color, zero in gray, unused positions blank", 12, muted]}],
    Row[Function[states, Column[{
      Pane[If[tick < Length[states], mono[IntegerString[states[[tick + 1]]], 14],
        label["No state after tick " <> IntegerString[Length[states] - 1], 13, muted]],
        {310, 34}, Scrollbars -> {Automatic, False}],
      bitChart[states, tick, window, 310]}, Spacings -> .3]] /@ traces, Spacer[18]]
  }, Spacings -> .6]];

OrbitComparisonView[r_] := comparisonView[r, 1, "Low"];
comparisonView[r_, initial_, window_] := Module[{a, b, last, d, traces},
  If[!validComparison[r], Return[bad["Supply a valid report from RunOrbitComparison."]]];
  {a, b} = Lookup[r["Focus"], {"Parent", "Child"}];
  last = Max[a["Ticks"], b["Ticks"]]; d = r["Deadline"];
  traces = {a["Trace"]["States"], b["Trace"]["States"]};
  With[{end = last, deadline = d, states = traces},
    DynamicModule[{pos = Min[initial, end], side = window},
      card[Column[{
        Row[{label[If[r["BaselineOnly"], "BASELINE ONLY", ToUpperCase[StringReplace[r["Outcome"], "_" -> " "]]], 16],
          label["Seeds 2 through " <> IntegerString[r["Cutoff"] - 1] <> "    /    descent by tick " <>
            IntegerString[d] <> "    /    bit limit " <> IntegerString[r["MaxBits"]], 13, muted]}, Spacer[20]],
        editLabel[r["Pair"]["edit"]],
        Row[{coverage[r["Parent"]], coverage[r["Child"]]}, Spacer[18]],
        If[r["EvidenceLimit"] === Null, Nothing,
          label["Evidence limit per list   " <> IntegerString[r["EvidenceLimit"]] <>
            "     /     counts include every tested seed", 12, muted]],
        Row[{label["Focus seed  " <> IntegerString[r["Seed"]], 14, teal],
          label["Horizon  " <> IntegerString[r["Horizon"]], 13, muted],
          If[deadline <= end, Button["Deadline " <> IntegerString[deadline], pos = deadline], Nothing]}, Spacer[18]],
        Row[{eventButtons[pos, a], eventButtons[pos, b]}, Spacer[18]],
        Row[{If[end > 0, Row[{Button["Start", pos = 0],
            Button["<", pos = Max[0, pos - 1], ImageSize -> 32],
            Slider[Dynamic[pos], {0, end, 1}, ImageSize -> 230],
            Button[">", pos = Min[end, pos + 1], ImageSize -> 32],
            Button["End", pos = end]}], label["Seed only", 12, muted]], Spacer[20],
          SetterBar[Dynamic[side], {"Low" -> "Low bits", "High" -> "High bits"}]}],
        Dynamic[comparisonFrame[states, pos, side], TrackedSymbols :> {pos, side}]
      }, Spacings -> .85]]]]];

exportPanel[record_] := With[{r = record["Comparison"], m = record["Manifest"], base = record["Baseline"]},
  Column[{
    Row[{label["Proposal index  " <> IntegerString[record["Index"]], 13, teal],
      label[Capitalize[m["source"]["kind"]] <> " pair", 13, muted],
      If[base === Null, label["No smaller cutoff", 13, muted],
        label["Below " <> IntegerString[base["cutoff"]] <> "    " <>
          StringReplace[base["outcome"], "_" -> " "], 13, muted]],
      label[Switch[record["Hit"], True, "Confirmed hit", False, If[r["BaselineOnly"], "Larger test skipped", "No hit"],
        _, If[base === Null, "", "Hit unresolved"]], 13, If[TrueQ[record["Hit"]], teal, muted]]}, Spacer[20]],
    comparisonView[r, r["Horizon"], "High"]
  }, Spacings -> .9]];

OrbitExportViewer[] := DynamicModule[{file = "", record = None},
  Column[{
    Row[{Button["Open example", file = "3729.export.json";
           record = ImportOrbitExport[FileNameJoin[{packageDir, file}]], Method -> "Queued"],
      Button["Choose export...", Module[{path = SystemDialogInput["FileOpen"]},
        If[StringQ[path], file = FileNameTake[path]; record = ImportOrbitExport[path]]], Method -> "Queued"],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}]}, Spacer[10]],
    Dynamic[Which[record === None, label["Open a saved pair for offline playback.", 12, muted],
      FailureQ[record], record, True, exportPanel[record]], TrackedSymbols :> {record}]
  }, Spacings -> 1.1]];

historyMenu = {"all" -> "All saved", "hits" -> "Hits", "flagged_hits" -> "Flagged hits",
  "false_positives" -> "False positives", "missed_hits" -> "Missed hits",
  "persist_64" -> "Missed and still split at 64", "filtered" -> "Follow-up"};

historyNote[p_] := Which[
  !p["Hit"], "False positive    /    probes missed the " <> If[First[p["Probed"]], "child", "parent"],
  p["Flagged"], "Hit flagged by the probes",
  !p["Persists64"], "Missed hit    /    both pass at 64",
  p["Fixed"], "Missed hit    /    a failing seed is fixed",
  True, With[{f = p["Followup"], first = p["Followup"]["first"]},
    Switch[f["kind"],
      "delayed_descent", "Descent at " <> IntegerString[first["ticks"]] <>
        "    /    latest descent at " <> IntegerString[f["latest_descent"]],
      "cycle", If[first["stop_reason"] === "repetition",
        "Repeat at " <> IntegerString[first["ticks"]] <> "    /    period " <> IntegerString[first["period"]],
        "Another seed reached a cycle"],
      "growth", "4,000-bit limit at tick " <> IntegerString[first["ticks"]] <> "    /    separate growth argument"]]];

(* Bind controls to the enclosing viewer. Only the selected comparison is
   embedded in playback, even when the user chooses all saved rows. *)
SetAttributes[historyPanel, HoldAll];
historyPanel[history_, filter_, selected_] := Module[
  {q = history["Quick"], c = history["Counts"], pairs = history["Pairs"], ids, current, p},
  ids = Keys[If[filter === "all", pairs, Select[pairs, historyFilters[filter]]]];
  current = If[MemberQ[ids, selected], selected, First[ids, None]];
  Column[{
    Row[{label[IntegerString[c["eligible"]] <> " eligible pairs", 14, teal],
      label[IntegerString[c["hits"]] <> " hits", 14],
      label[IntegerString[c["flagged_hits"]] <> " flagged", 14],
      label[IntegerString[c["missed_hits"]] <> " missed", 14],
      label[IntegerString[c["false_positives"]] <> " false positives", 14]}, Spacer[18]],
    label["First " <> IntegerString[q["eligible"]] <> " pairs    /    hits found  " <>
      IntegerString[q["hits"]] <> "    /    required  " <> IntegerString[q["threshold"]] <>
      If[q["feasible"], "    /    threshold met", "    /    stop before training"], 13, If[q["feasible"], teal, amber]],
    Row[{label["Filter"], PopupMenu[Dynamic[filter, (filter = #; selected = Automatic) &], historyMenu],
      label[IntegerString[Length[ids]] <> " of " <> IntegerString[Length[pairs]] <> " saved", 12, muted],
      Spacer[8], If[current === None, Nothing, Row[{label["Pair"],
        With[{id = current}, PopupMenu[Dynamic[Replace[selected, Automatic -> id], (selected = #) &], ids]]},
        Spacer[10]]]}, Spacer[12]],
    If[current === None, label["No pairs match this filter.", 13, muted],
      p = pairs[current];
      Column[{Row[{label["Pair  " <> IntegerString[current], 13, teal],
        label["Proposal  " <> IntegerString[p["Proposal"]], 13, muted],
        label[historyNote[p], 13]}, Spacer[18]], OrbitComparisonView[p["Comparison"]]}, Spacings -> .8]]
  }, Spacings -> .9]
];

OrbitHistoryViewer[] := DynamicModule[{file = "", history = None, filter = "all", selected = Automatic},
  Column[{
    Row[{Button["Open history", file = "historical.json"; filter = "all"; selected = Automatic;
          history = ImportOrbitHistory[FileNameJoin[{packageDir, file}]], Method -> "Queued"],
      Button["Choose summary...", Module[{path = SystemDialogInput["FileOpen"]},
        If[StringQ[path], file = FileNameTake[path]; filter = "all"; selected = Automatic;
          history = ImportOrbitHistory[path]]], Method -> "Queued"],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}]}, Spacer[10]],
    Dynamic[Which[history === None, label["Browse the stored hits and false positives offline.", 12, muted],
      FailureQ[history], history, True, historyPanel[history, filter, selected]],
      TrackedSymbols :> {history, filter, selected}]
  }, Spacings -> 1.1], UnsavedVariables :> {file, history, filter, selected}];

(* Local controls only. These functions do not parse or execute a source file. *)
examples = {
  {"3729 A   /   six ones", 504, 6, BitAnd[2 #, BitXor[64 #, # + 7]] &},
  {"3729 B   /   one edit", 504, 1, 0 &},
  {"Shortcut Collatz", 27, 59, If[OddQ[#], Quotient[3 # + 1, 2], Quotient[#, 2]] &},
  {"15043   /   cycle", 1466, 8, If[OddQ[#], BitShiftRight[#, 7], 7 + BitXor[BitShiftRight[#, 5], 2 #]] &},
  {"5638   /   delayed descent", 1008, 86, If[OddQ[#],
      BitAnd[64 #, 4 BitShiftRight[#, 1]], BitOr[7, #, BitShiftRight[#, 6] + BitXor[#, 7]]] &},
  {"3533   /   growing block", 1225, 8, If[OddQ[#],
      BitOr[BitAnd[#, BitShiftRight[#, 7]], 16 BitXor[6, #]], BitXor[BitAnd[#, 5], 1]] &}
};

OrbitExplorer[] := DynamicModule[{choice = 1, seed = "504", ticks = 96},
  Column[{
    Grid[{{"Rule", PopupMenu[Dynamic[choice, (choice = #; seed = IntegerString[examples[[#, 2]]]) &],
        MapIndexed[First[#2] -> First[#1] &, examples]],
      "Seed", InputField[Dynamic[seed], String, FieldSize -> 11, ContinuousAction -> False],
      Button["Reset", seed = IntegerString[examples[[choice, 2]]]; ticks = 96]},
      {"Steps", SetterBar[Dynamic[ticks], {16, 32, 64, 96, 128}], SpanFromLeft, SpanFromLeft, SpanFromLeft}},
      Alignment -> Left, Spacings -> {1, .8}],
    Dynamic[If[decimal[seed],
      With[{example = examples[[choice]]},
        OrbitView[OrbitTrace[example[[1]], example[[4]], FromDigits[seed], ticks], example[[3]]]],
      label["Enter a nonnegative decimal integer and press Return.", 13, amber]],
      TrackedSymbols :> {choice, seed, ticks}]}, Spacings -> 1.1]];

(* Only the Run button invokes Python. Moving the tick slider reuses the result. *)
pythonRules = {"examples/3729-a.json" -> "3729 A", "examples/3729-b.json" -> "3729 B",
  "examples/shortcut.json" -> "Shortcut Collatz", "examples/15043.json" -> "15043",
  "examples/5638.json" -> "5638", "examples/3533.json" -> "3533"};
exampleSeeds = AssociationThread[Keys[pythonRules], examples[[All, 2]]];
SetAttributes[rulePicker, HoldAll];
rulePicker[file_, seed_] := Row[{
  SetterBar[Dynamic[file, (file = #; seed = IntegerString[exampleSeeds[#]]) &], pythonRules],
  Spacer[12], Button["Choose rule...", Module[{p = SystemDialogInput["FileOpen"]},
    If[StringQ[p], file = p]], Method -> "Queued"]}];

Options[OrbitRunner] = Options[RunOrbitTrace];
OrbitRunner[OptionsPattern[]] := With[{python = OptionValue["PythonExecutable"],
    maxSteps = OptionValue["MaxSteps"], maxBits = OptionValue["MaxBits"]},
  DynamicModule[{file = "examples/3729-a.json", seed = "504", ticks = "96", output = None},
    Column[{
      rulePicker[file, seed],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}],
      Row[{"Seed  ", InputField[Dynamic[seed], String, FieldSize -> 15],
        Spacer[16], "Steps  ", InputField[Dynamic[ticks], String, FieldSize -> 7], Spacer[16],
        Button["Run Python", output = If[decimal[seed] && decimal[ticks],
          RunOrbitTrace[file, FromDigits[seed], FromDigits[ticks], "PythonExecutable" -> python,
            "MaxSteps" -> maxSteps, "MaxBits" -> maxBits],
          bad["Enter whole nonnegative numbers without leading zeros."]], Method -> "Queued"]}],
      Dynamic[Which[output === None, label["Select a rule and run it to see the trace.", 12, muted],
        FailureQ[output], output,
        True, Column[{label["Last run    /    seed " <> IntegerString[First[output["States"]]] <>
            "    /    " <> IntegerString[Length[output["States"]] - 1] <> " steps", 12, muted],
          OrbitView[output]}]], TrackedSymbols :> {output}]
    }, Spacings -> 1.1]]];

Options[OrbitAnalyzer] = Options[RunOrbitTrace];
OrbitAnalyzer[OptionsPattern[]] := With[{python = OptionValue["PythonExecutable"],
    maxSteps = OptionValue["MaxSteps"], maxBits = OptionValue["MaxBits"]},
  If[!natural[maxSteps] || !natural[maxBits] || maxBits == 0,
    Return[bad["MaxSteps must be a nonnegative integer and MaxBits a positive integer."]]];
  DynamicModule[{file = "examples/5638.json", seed = "1008", deadline = "64", horizon = "96",
      bits = IntegerString[maxBits], output = None},
    Column[{
      rulePicker[file, seed],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}],
      Grid[{Append[label[#, 12, muted] & /@ {"Seed", "Deadline", "Horizon", "Bit limit"}, ""],
        {InputField[Dynamic[seed], String, FieldSize -> 11], InputField[Dynamic[deadline], String, FieldSize -> 5],
        InputField[Dynamic[horizon], String, FieldSize -> 5], InputField[Dynamic[bits], String, FieldSize -> 6],
        Button["Analyze", output = Which[
          !AllTrue[{seed, deadline, horizon, bits}, decimal], bad["Enter whole numbers without signs or leading zeros."],
          FromDigits[bits] > maxBits, bad["Choose a bit limit at most " <> IntegerString[maxBits] <> "."],
          True, RunOrbitAnalysis[file, FromDigits[seed], FromDigits[deadline], "Horizon" -> FromDigits[horizon],
            "PythonExecutable" -> python, "MaxSteps" -> maxSteps, "MaxBits" -> FromDigits[bits]]],
          Method -> "Queued"]}}, Alignment -> Left, Spacings -> {1, .25}],
      Dynamic[Which[output === None, label["Click Analyze to test the deadline and inspect the stopping tick.", 12, muted],
        FailureQ[output], output, True, OrbitAnalysisView[output]], TrackedSymbols :> {output}]
    }, Spacings -> 1.1]]];

pairFiles[id_] := {"examples/" <> id <> If[id === "3729", "-a", ""] <> ".json",
  "examples/" <> id <> "-b.json"};

Options[OrbitComparer] = Append[Options[RunOrbitTrace], "MaxCutoff" -> 4096];
OrbitComparer[OptionsPattern[]] := With[{python = OptionValue["PythonExecutable"],
    maxSteps = OptionValue["MaxSteps"], maxBits = OptionValue["MaxBits"], limit = OptionValue["MaxCutoff"]},
  If[!AllTrue[{maxSteps, maxBits, limit}, natural] || maxBits == 0 || limit < 3,
    Return[bad["Use a nonnegative MaxSteps, a positive MaxBits and a MaxCutoff of at least three."]]];
  DynamicModule[{pair = "3729", cutoff = "512", deadline = "32", horizon = "32", focus = "",
      bits = IntegerString[maxBits], output = None},
    Column[{
      Row[{label["Pair"], SetterBar[Dynamic[pair, (pair = #; focus = "") &],
        {"3729", "15043", "5638", "3533", "16813"}]}, Spacer[10]],
      Row[{label["Exclusive cutoff"], InputField[Dynamic[cutoff], String, FieldSize -> 6],
        SetterBar[Dynamic[cutoff, (cutoff = #; focus = "") &],
          {"256" -> "8 bits", "512" -> "9 bits", "4096" -> "12 bits"}],
        label["Blank focus selects a seed automatically.", 12, muted]}, Spacer[10]],
      Grid[{Append[label[#, 12, muted] & /@ {"Deadline", "Horizon", "Bit limit", "Focus seed"}, ""],
        {InputField[Dynamic[deadline], String, FieldSize -> 5], InputField[Dynamic[horizon], String, FieldSize -> 5],
         InputField[Dynamic[bits], String, FieldSize -> 6], InputField[Dynamic[focus], String, FieldSize -> 7],
         Button["Compare", output = Which[
           !AllTrue[{cutoff, deadline, horizon, bits}, decimal] || (focus != "" && !decimal[focus]),
             bad["Enter whole numbers without signs or leading zeros."],
           FromDigits[bits] > maxBits, bad["Choose a bit limit at most " <> IntegerString[maxBits] <> "."],
           True, RunOrbitComparison[Sequence @@ pairFiles[pair], FromDigits[cutoff], FromDigits[deadline],
             "FocusSeed" -> If[focus === "", Automatic, FromDigits[focus]], "Horizon" -> FromDigits[horizon],
             "MaxBits" -> FromDigits[bits], "MaxCutoff" -> limit, "MaxSteps" -> maxSteps,
             "PythonExecutable" -> python]], Method -> "Queued"]}}, Alignment -> Left, Spacings -> {1, .25}],
      Dynamic[Which[output === None, label["Click Compare to test both rules and inspect one shared start.", 12, muted],
        FailureQ[output], output, True, OrbitComparisonView[output]], TrackedSymbols :> {output}]
    }, Spacings -> 1.1]]];

End[];
EndPackage[];
