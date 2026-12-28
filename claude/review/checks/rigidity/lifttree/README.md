# The lift tree of 1494's quotient system, counted level by level (board, 27 December)

A chain of k lifts from the word 1 whose waits are all at most D is the same as a path of R from 0 whose first arrivals at widths 1, 2, ..., k+1 are at most D ticks apart.

- `lifttree.cpp D LEVELS CAP` (`g++ -O3 -march=native`): rows at each first arrival and the number of paths, for wait limit D.
- `lifttree_check.py D...`: second implementation with sets of rows, for the limits that die out (a second for D up to 9).
- `results.txt`: the runs quoted on the board.
- `offspring.cpp D LEVELS CAP LOOK seed [dump level]`: the same tree one parent at a time: childless share, children per parent, parents per child, and (LOOK >= LEVELS) the reduced tree, the rows of each level with a descendant at the last level. Above CAP rows it keeps a random sample; the scaled row counts are then NOT reliable (children are shared by about seven parents), only survival is.
- `tops.cpp D LEVELS`: distinct top-m bit patterns per level. `results-growth.txt`: the runs quoted on the board.
- `follow.cpp D LEVELS`: checks the projection (S_{j+1} inside {2r, 2r+1 : r in S_j}), then counts distinct follower sets of depth 6, 10, 14 and the least number of low bits of a row that determines its follower set. `periodic.cpp D LEVELS`: rows that are periodic below the top.
