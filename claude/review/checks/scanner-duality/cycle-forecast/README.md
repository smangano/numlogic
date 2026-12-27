# How many cycles of 1494 to expect at each period

A row is the bit at one position over a lap of p ticks, read as a cyclic word. The two lowest rows determine every row above them. A **history** is a pair of neighbouring rows of lap p whose rows above it end in zeros. `T` is the number of histories. A history is a cycle point exactly when the row below the pair is the pair's upper row shifted by one tick. That is one condition per tick, so about `T / 2^p` cycle points, and `T / (p 2^p)` cycles, are expected.

- `count.cpp p [seconds] [progress seconds] [threads] [chunks] [progress file]`: exact `T`, and every cycle of lap p at any width. When cores fall idle, a busy core hands them half of its unexplored nodes. A row with more than 16 free cells below it gets its children built one cell at a time, so memory stays small (under 120 MB at laps 33 to 39; the version before ran out of 15 GB at lap 45). The shuffled tops are cut into chunks (64 by default), and each finished chunk is appended to `progress-<p>.txt`; a rerun skips the chunks already there, so a stop loses at most one chunk. A full-lap cycle point is printed to stderr when found, and tops over 2^30 nodes are named. `TOPS=hex,hex` counts only those tops. Build with `g++ -O3 -march=native -pthread -o count count.cpp`. Its output is identical to the first version for laps 1 to 36, and a stop after 6 s plus a resume at lap 33 gives the same line. On four cores here lap 33 takes 20 s, lap 36 takes 4.7 minutes.
- `counts.txt`: its output for laps 1 to 39. "True points by lap" lists cycle points by their least period.
- `verify_new.py`: rebuilds the 33- and 39-tick cycles from their parity words and replays them with the base-six scan.
- `windows.cpp p`: for K rows below every lap-p boundary, the count for 1, 2, 4 and 8 laps under that boundary, using "m laps = (one lap)^m". Lap 24 takes 16 s.
- `eig.py cut k ...`: tests that rule. Spectrum of one lap with k free rows under the 12-tick boundary at a given cut (numpy and scipy).
- `cost.cpp p seconds cap seed seconds1 cap1`: predicts the work of `count.cpp` at lap p without running it. Tops whose row repeats inside the lap are counted in full, up to `cap1` nodes each, for `seconds1`. The other tops are sampled at random for `seconds`, up to `cap` nodes each. At laps 33, 36 and 39 the true work was 2, 10 and 6.6 times its prediction, because a few rare tops hold most of it.
- `heavy.cpp p cap1 cap2 keep skip`: screens all repeating tops with `cap1`, then counts the largest `keep` of them, after skipping `skip`, up to `cap2` nodes each, one thread per top.

## Where the work goes (27 Dec)

Almost all of the work sits under a few sparse tops, which is why the sampling estimate of `cost.cpp` fell short.

- Lap 33: the top with a single one holds 6.86e9 of 7.43e9 nodes (92%).
- Lap 36: four tops hold 98% of 1.026e11 nodes: `800800800` (one one every 12 ticks, above the 12-tick cycles) 7.07e10, the single one 2.56e10, `900024000` (lap 18) 3.25e9, `900000000` 1.42e9.
- The single-one top alone (`TOPS=`): 1.7e6, 6.9e6, 4.1e7, 6.86e9, 2.56e10, 7.26e10 nodes at laps 24, 27, 30, 33, 36, 39. The new 33- and 39-tick cycles both lie under it.
- Lap 45, first attempt (the version before the chunks): all 56,393,861 tops started and 2.2e12 nodes counted in 1 h 50 min on four cores, ten times the estimate, then the container restarted. That version recorded nothing before the end, so no partial result survives.
