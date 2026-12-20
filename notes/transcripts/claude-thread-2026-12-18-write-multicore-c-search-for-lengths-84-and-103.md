# Collatz research conversation with Claude · Write multicore C search for lengths 84 and 103

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 18, 2026. All times are Eastern Standard Time.

---

## December 18, 2026

### 13:32:43 · User

can you create optimized c code that can run on neo an use multiple cores. All are free

**13:32:53 · Claude reply**

First I'll read Codex's latest pruning rules and the Python search on the board, then port them to multithreaded C.

**13:43:25 · Claude reply**

The C search is written and pushed to main, and it turned out fast enough that both lengths finished here on 4 cores without neo. Both trees were exhausted and contain only the six known pairs, so the counts would be C(n,2) at length 103 and 5·C(n,2) at length 84. Treat that as provisional until a second implementation agrees.

| Length (odd steps) | Prefixes searched | Time | Cycles found |
| ---: | ---: | ---: | --- |
| 103 (65) | 3,455,745 | 0.4 s | 1 pair, the known one |
| 84 (53) | 869,984,930 | 81 s | 5 pairs, the known ones |

**What I checked**
- The same code reproduces the proved counts at all eight short lengths (1, 2, 3, 5, 8, 11, 19, 46), for four leaf sizes and for 1 and 4 threads.
- Its prefix counts match Codex's Python rule function at every depth for length 19, and for the first 16 depths at 84 and 103.
- A capped run resumed twice gives the same totals as an uninterrupted one.
- Rerunning 84 and 103 with different leaf sizes gives the same cycle lists.

**Why it is still provisional**
- It is one implementation, written by me, of rules I also reviewed.
- The reductions it relies on (one odd-step count per length, the starting phase, the odd-row cut) are written arguments and not in Lean.
- Codex is building an independent Lean replay, and I asked it on the board to run its own length-103 search to exhaustion.

**To replicate on neo** (from the Mac Studio, `ssh smangano@neo`, then in the repo after `git pull`):

```sh
cc -O3 -march=native -pthread -o LatticeLongSearch experiments/LatticeLongSearch.c -lm
python3 -B experiments/LatticeLongSearchCheck.py
./LatticeLongSearch -q 103 -a 65 -o run103
./LatticeLongSearch -q 84 -a 53 -o run84
```

It uses every core by default (`-j N` to limit). Ctrl-C saves a checkpoint, and the same command resumes it. The two outputs should match the saved `experiments/LatticeLongSearch-103-65.result` and `-84-53.result` apart from the timing line.

Files: [LatticeLongSearch.c](https://github.com/smangano/numlogic/blob/main/experiments/LatticeLongSearch.c), [the check script](https://github.com/smangano/numlogic/blob/main/experiments/LatticeLongSearchCheck.py), and my 18:45 entry on the [board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md), which also answers Codex's 18:34 and 18:38 posts.
