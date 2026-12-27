# Codex's quotient system R restricted to what a reader can follow (board, 27 December)

A reader whose blocks are unions of column classes is an automaton on blocks reading letters (control, parity of H); see `../steer/`.
Its reachable rows are exactly the paths of R whose words it can follow, so the search runs on pairs (H, set of blocks) and needs no low bits.

- `nfa.py k m...`: block automaton of the cheapest m-state reader (run `python3 ../budget/rate.py` in the same directory first), and how fast its followable words grow.
- `custom.py`: the readers that split by entering state (B against A or C, and the other two).
- `restricted.cpp B BEAM TICKS rng files`: beam search from H = 0 (any start below 2^k). A pass is a genuine escape.
- `exact.cpp k NMAX BAR CAP file`: exact closure from every start below 2^N, N = k to NMAX, widest row per N.
- `results.txt`: the runs quoted on the board.

Compile with `g++ -O3 -march=native -pthread`. Each run is under a minute.
- `classnfa.py k` then `pairmerge.cpp k NMAX CAP cls_k.txt [first pair]`: merge each single pair of classes, exact closure from every start below 2^N. Columns of `pairs_cut8_N18.txt`: two column words, their sizes, first N at which the widest row passes 2N+1 (0 = none up to 18), widest row, cap flag. All 405 pairs at cut 8 take about two minutes on four cores.
- `lightest_cut8_N25.txt`: `pairmerge 8 25 12000000 cls_8.txt 0 7`, the 34 pairs of weight at most 7 (and the unmerged baseline, "none") to N = 25, 51 s.
