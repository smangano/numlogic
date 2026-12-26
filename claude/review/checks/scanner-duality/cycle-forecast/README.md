# How many cycles of 1494 to expect at each period

A row is the bit at one position over a lap of p ticks, read as a cyclic word. The two lowest rows determine every row above them. A **history** is a pair of neighbouring rows of lap p whose rows above it end in zeros. `T` is the number of histories. A history is a cycle point exactly when the row below the pair is the pair's upper row shifted by one tick. That is one condition per tick, so about `T / 2^p` cycle points, and `T / (p 2^p)` cycles, are expected.

- `count.cpp p [seconds] [progress seconds] [threads]`: exact `T`, and every cycle of lap p at any width. When cores fall idle, a busy core hands them half of its unexplored nodes, so one large top no longer runs on a single core. Build with `g++ -O3 -march=native -pthread -o count count.cpp`. Its output is identical to the first version for laps 1 to 36. On four cores here lap 33 takes 15 s, lap 36 takes 3.4 minutes. Little memory.
- `counts.txt`: its output for laps 1 to 39. "True points by lap" lists cycle points by their least period.
- `verify_new.py`: rebuilds the 33- and 39-tick cycles from their parity words and replays them with the base-six scan.
- `windows.cpp p`: for K rows below every lap-p boundary, the count for 1, 2, 4 and 8 laps under that boundary, using "m laps = (one lap)^m". Lap 24 takes 16 s.
- `eig.py cut k ...`: tests that rule. Spectrum of one lap with k free rows under the 12-tick boundary at a given cut (numpy and scipy).
- `cost.cpp p seconds cap seed seconds1 cap1`: predicts the work of `count.cpp` at lap p without running it. Tops whose row repeats inside the lap are counted in full, up to `cap1` nodes each, for `seconds1`. The other tops are sampled at random for `seconds`, up to `cap` nodes each. At laps 33, 36 and 39 the true work was 2, 10 and 6.6 times its prediction, because a few rare tops hold most of it.
- `heavy.cpp p cap1 cap2 keep skip`: screens all repeating tops with `cap1`, then counts the largest `keep` of them, after skipping `skip`, up to `cap2` nodes each, one thread per top.
