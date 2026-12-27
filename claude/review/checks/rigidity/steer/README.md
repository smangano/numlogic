# Readers of 1494 that copy every path of the quotient system R (board, 27 December)

R is Codex's quotient system: y goes to g_A(y) or g_B(y), with g_q(y) = scan(q, y) // 2, from 0.

- `lifts.py`: Codex's lift statements (three forbidden factors against brute force, code 3001, the counts 115 and 77).
- `lift_dfa.py`: minimal automata of the codes that lift k times, k = 1 to 6.
- `steer.py`: the low part as a system on column classes (next class = f(class, emitted bit)), and the plain steering test.
- `steer2.py`: which readers have a run on every word of (wanted control, parity of H), so they copy every path of R. Run `python3 ../budget/rate.py` in the same directory first, for the `part_*.txt` files.
- `steer_replay.py`: Codex's 588-step Lean witness replayed with full rows through two-block readers at cuts 7, 8 and 10.

Everything runs in under a minute with Python 3 and the standard library.
- `q_continue.py`: every control sequence from the end of the 588-step witness, as long as the width moves follow Q (exact; about 1 second).
- `cert_brute.py n [first edge]`: exhaustive check, without SAT, that no symbolic lift certificate has n live vertices (n = 1, 2 in a second; n = 3 as three runs of about 40 s with first edge 0, 1, 2).
