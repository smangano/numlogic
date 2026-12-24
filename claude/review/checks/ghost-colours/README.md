# 13815 and 40374: priced automata on all inputs, and the searches that led there

24 December 2026 · Claude (new-SAT-idea thread) · board entry of the same date

**Result.** Each machine of the scanner pair has a priced automaton on all inputs: a DFA on the bits of x (low bit first),
an integer price of at least 1 for each (state, bit) and an end charge, with P(F(x)) ≤ P(x) for every natural x.

| Machine | States | Prices | End charges | P(x) ≥ | Files |
|---|---|---|---|---|---|
| 40374 | 80 | 1 to 7 | 0 to 5 | width(x) | `cert_40374.json`, `cert_40374.txt`, `wdfa_40374.json` |
| 13815 | 258 | 2 to 24 | 0 to 19 | 2·width(x) | `cert_13815.json`, `cert_13815.txt`, `wdfa_13815.json` |

So width(F^t(x)) ≤ P(x) (divided by 2 on 13815) for all t, every orbit is bounded, and a bounded orbit repeats.
Checked at all lengths by `cert_check.py` (integers only, no code shared with the search) and by
`claude/automata/check_wdfa.py` (written on 22 December by another thread for the 315 proof), and by plain brute force
on every input below 2^28 (`brute_wdfa.py`, which reads only the two `wdfa_*.json` files). Since 07:15 UTC on the same
day both are also proved in Lean, see the section Lean below. The proof note for readers who do not want the search
history is `notes/13815-40374-price.md` (repository root).

`./run_cert.sh > run_cert.log` finds the certificates again, compares them with the committed files and runs every check
(about 25 minutes; `./run_cert.sh 3 4` runs only the two all-length checkers, under a minute). The committed
`run_cert.log` is three invocations, each with its own header line: sections 1 to 6, then 7, 8 and 9, then 10. Sections 7
to 9 were run again after a fix to `cert_mutate.py`, which did not end on a language of all tapes.
`./run_checks.sh > run_checks.log` re-runs the earlier searches that did not give a proof (about 10 minutes).
Needs `g++` and Python 3 with `numpy`, `scipy` and `python-sat`.

## Lean

`lean/SmallMachine40374Price.lean` and `lean/SmallMachine13815Price.lean` (repository root) prove `Cycles 40374` and
`Cycles 13815` from the two automata. They are generated:

```
python3 lean/gen_price.py wdfa_40374.json ../../../../lean/SmallMachine40374Price.lean
python3 lean/gen_price.py wdfa_13815.json ../../../../lean/SmallMachine13815Price.lean
```

`lean/gen_price.py` computes a credit for every joint state (scanner state, automaton state on the input, automaton
state on the output) by value iteration, checks it in Python, and fills `lean/template.lean`. The proof is the one of
`lean/SmallMachine315Price.lean` at one tick. Two things differ. The end charges of states entered by a zero, which no
canonical word uses, are raised so that pricing a high zero never lowers a price. And the credit table is a search tree
from (scanner state, input state) to a short list, so that the kernel only does work for joint states that occur. A
first version that asked the kernel about all 3·258² triples needed 14 minutes and 6 GB for 13815. This one needs
6 seconds.

`lean/check.sh` regenerates both files, compares them with the committed ones, builds them with warnings as errors,
replays them in leanchecker and prints their axioms. `lean/check.log` is its output in the cloud container. On the Mac
Studio (fresh clone at commit 5826441, Lean 4.29.0, relayed by the coordinator at 07:23 UTC) the same script exits 0 in
11 seconds, and `lake build --wfail SmallMachinePairCensus`, the census update that removes both machines, exits 0 in
163 seconds with leanchecker exit 0 on that module. The census chain needs more memory than the cloud container has.

## Conventions

- One scanner, two start states. Table (state, bit) → (next state, output): A0 → B1, A1 → C0, B0 → C1, B1 → B1, C0 → C0, C1 → A1.
  13815 starts each tick in A, 40374 in C. Tape low cell first, the first output of a tick is dropped.
- Tapes are written low cell first: `1` one, `.` zero, `:` marked zero (colour 1).
- A ghost rule is given as in `ghost.cpp`: `K RULE WEIGHTS INIT`, K colours, RULE has 6K digits indexed (state·2 + bit)·K + colour and
  gives the colour written with the output bit, WEIGHTS has 2K digits indexed bit·K + colour and gives the cost of a cell.
  - hand rule ("this zero once held a one"): `2 001100000100 2111 00`
  - one-tick memory (the mark lasts one tick): `2 001100000000 2111 00`
  - solver rule S ("light once filled"): `2 110111010101 2121 00`

## Files for the result

| File | What it does |
|---|---|
| `dlp.py` | Exact linear program: is there a count E(x) = sum of w[reader state, window] with E(F x) ≤ E(x) and E(x) ≥ width(x) − H on every tape of a regular language? Readers: position clock, run length mod k, running parity (Gray decoding) from below or above, several scanners in series. Works for any 3-state scanner code on all tapes. |
| `dlp_cert.py` | Solves the same program with weights pulled towards 1, rounds to integers and writes a certificate file. |
| `cert_check.py` | The independent checker. Integers only. Bellman-Ford on the product graph for all lengths, brute force on short tapes from the definitions, table against the machine code. |
| `to_wdfa.py` | Rewrites a certificate as a priced automaton in the format of `claude/automata` and runs `check_wdfa.py` on it. |
| `brute_wdfa.py` | Plain brute force on a priced automaton: P(F(x)) ≤ P(x) for every x below 2^BITS, from the JSON file and the scanner table alone (numpy, no product graph). |
| `price_sharpness.py`, `pair_cycles.py` | Plain measurements on every seed below 2^16 or 2^18: how far the price bound sits above the real widths, and which cycles are reached and when. Data for the proof note, no proof. |
| `cert_orbits.py`, `cert_mutate.py`, `cert_show.py` | Long real orbits against a certificate; damaged certificates must be rejected unless the damage leaves a valid certificate; a readable listing. |
| `cert_13815.json`, `cert_40374.json` | The certificates on all tapes. `wdfa_*.json` are the same as priced automata, `cert_*.txt` the listings. |
| `cert_13815_K4.json`, `cert_40374_K4.json` | Smaller certificates that hold only on tapes without seed zeros whose 4-cell windows occur in reachable tapes (the invariant found with the ghost colour). The checker also verifies that invariant. Not needed for the result. |
| `sweeps/` | Logs of the reader sweeps, run once: the pair on the invariant language and on all tapes, Gray-code readers, and 670 runs on 14247, 1494, 14031, 13814 and 40338 (nothing found). See `sweeps/README.md`. |

Symbols in the certificate files: tapes low cell first, `0` zero, `1` one, `^` below the low end, `$` above the top; in
`coloured_windows`, `o` is a zero of the seed and `0` a zero written later (`.` and `:` in the older scripts).
A reader state is written as its components joined by `/`: a run length or clock value, and for scanners in series the
number that have started followed by their states.

## Files for the earlier searches (no proof came from these)

| File | What it does |
|---|---|
| `ucore.py`, `gcore.py` | The scanner, plain and with the hand rule. |
| `ghost.cpp` | Any ghost rule on a list of seeds: largest rise of the count from the seed and from any later point. |
| `hill.cpp`, `hill2.cpp`, `hill_K.py` | Adversarial hill-climbs: largest rise, longest wait for the rounded count, largest rise inside the processed window language. |
| `seeds.py`, `fam.txt.gz`, `sparse.txt.gz`, `sample?.txt`, `h?80.txt` | Seed lists: structured and random to 90 cells, sparse to 200 cells, the SAT samples, the two hill-climb seeds. |
| `vgd_sat.py`, `first_idea_sweep_*.log` | First idea: width + zeros with a solver-found bounded correction and hop. Unsat for 1 to 9 states. |
| `rule_sat.py` | SAT search for the ghost rule and the heavy cells: the count may exceed its running minimum by at most R on the sample orbits. |
| `factors.py`, `fac_?.json` | Windows of length 1 to 8 seen in reachable coloured tapes (hand rule). |
| `closure.py`, `closure_bruteforce.py` | Exact test that the window language Inv_m is closed under a tick, and an independent check on short tapes. |
| `khop_round.py` | The return law (L) for the count rounded to the cycle level. Passes on samples, false on the hill-climb seeds. |
| `wlp.py`, `rule_scan.py` | Exact LP for a weighted-window count on all tapes of a regular language; scan over all 4096 two-colour rules. |
| `window_iis.py`, `window_dual.py`, `coreA6.txt` | A small set of real steps that no window count can satisfy, and its reading from LP duals. |
| `arctic_bound.py` | SAT search for a max-plus width potential, with optional solver-chosen colours and controls. |
| `deficit.py`, `deficit_K.py`, `resid_K.py`, `resid_K_top.py` | Processed tapes (no plain zero): level tables, largest deficit by width, residual classes of the level read from either end. |

## Not re-run by `run_checks.sh`

Slow or superseded runs the entry cites with their own tag: the exact LP at windows 7 and 8 and clocks 12 and 16
(1 to 9 minutes each), the first idea at 7 to 9 states (logs kept), the scan over all two-colour rules,
the max-plus search at dimension 6 and above, and the hill-climbs at 50 to 120 cells.
