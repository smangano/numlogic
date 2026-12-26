# How disagreements between two columns of 1494 move down

- `bitrule.py`: the three-row bit rule on random orbits.
- `react.py`: next-row flips forced by each birth shape, exhaustive on seven-tick windows.
- `births_real.py`: the birth lemma on the 43 known cycles (`cycles.txt`, least members), each against itself half a period later.
- `narrow.cpp W 300`: how long a new disagreement fits in a window of W-2 ticks that moves at most one tick per row. Build `g++ -O3 -march=native -fopenmp`. W = 8 takes 4 s and 100 MB, W = 9 about a minute and 1 GB.
- `jump.cpp K`: the same for K ticks with no limit on how far the window moves (K up to 5, 10 s).
- `show.cpp W 300`: prints a narrow disagreement that persists.
- `rank3.py`: independent rank of the three-tick weight system (about 80 s).
- `sat.py K [N]`: the same question as `jump.cpp` by SAT (`pip install python-sat`), window free to jump. N counts rows after the first row below the birth. K = 7 takes about two minutes.
- `edge.cpp R|L K G J T`: rigorous speed limits for the right or left edge of a disagreement, e.g. `R 4 1 1 48`.
- `wall.py`: the wall law, exhaustive on its cells and on the 43 known cycles at every lag (a few seconds).
- `reach.cpp R|L K G T`: edge speeds over the edge states a birth can reach, e.g. `L 3 1 60`. This is where the law was first seen.
- `rightwall.py`: the backward table, the forced period-3 rows, and the rows of ones on the 43 known cycles (a few seconds).
- `standsat.py`: longest standstill of a right edge for widths 1 to 8 (about 20 s, needs python-sat).
- `still.cpp K [cap]`: exact longest life of a new disagreement in a fixed window of K ticks. K = 8 takes 10 s, K = 9 about 100 s and 6 GB.
