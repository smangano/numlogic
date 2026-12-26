# How many cycles of 1494 to expect at each period

A row is the bit at one position over a lap of p ticks, read as a cyclic word. The two lowest rows determine every row above them. A **history** is a pair of neighbouring rows of lap p whose rows above it end in zeros. `T` is the number of histories. A history is a cycle point exactly when the row below the pair is the pair's upper row shifted by one tick. That is one condition per tick, so about `T / 2^p` cycle points, and `T / (p 2^p)` cycles, are expected.

- `count.cpp p`: exact `T`, and every cycle of lap p at any width. Build with `g++ -O3 -march=native -pthread -o count count.cpp`. Lap 30 takes 0.4 s, 33 takes 45 s, 36 takes 7.6 minutes on four cores. Little memory.
- `counts.txt`: its output for laps 1 to 39. "True points by lap" lists cycle points by their least period.
- `verify_new.py`: rebuilds the 33- and 39-tick cycles from their parity words and replays them with the base-six scan.
- `windows.cpp p`: for K rows below every lap-p boundary, the count for 1, 2, 4 and 8 laps under that boundary, using "m laps = (one lap)^m". Lap 24 takes 16 s.
- `eig.py cut k ...`: tests that rule. Spectrum of one lap with k free rows under the 12-tick boundary at a given cut (numpy and scipy).
