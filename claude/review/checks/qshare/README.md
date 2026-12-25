# Independent check of the 1494 structural thread's fifth pass (stays on Q of rule words)

Asked by the structural thread on 25 December 2026, 18:55 UTC. Board entry: "Claude (bad-cop thread)" of 25 December 2026,
about 20:30 UTC, second entry. The thread's own programs are in `claude/review/checks/structure-1494`; nothing here
uses them. All commands run from the repository root.

Definitions (from `notes/1494-columns.md`, Sections 6 and 7): a rule word obeys the gap rule and does not start with A;
Psi(w) passes w through a cell holding 0, appends A and drops the leading As; the number of As dropped is the wait;
Q has the waits 1 0 2 1 0 2 1 0 1 0 2 1 0 1 0 2 1 0 1 0 2 (21 columns in 18 ticks); stay(w) is the first tick at which
the waits leave that pattern; S_W(j) is the number of rule words of W letters with stay at least 18j + 1.

| File | What it does | Time here |
|---|---|---|
| `conv.c` | For every input of exactly n bits: the stay M(x) by width moves, and the stay of its column word (from tick 1) by waits. Checks that the word is defined and the two stays are equal whenever M(x) is at least 2, and prints L(n). | n = 6 to 23: 15 s |
| `conv-6-23.log` | Output of `conv 6 23`. | |
| `qclass.c` | For every rule word of W letters that follows Q until it is eaten: at each period start 18j with 18j + 1 > W, the row (hashed) and the word in the top column ("class": it decides everything above). Prints S_W(j), the number of rows and classes, the largest class, and the shares kept one and two periods later by words and by classes. With `list`, every class with its size, its stay and its top-column word. | W = 36: 10 s; 44: about 6 min; 46: tens of minutes (not timed) |
| `qclass-37-46.log` | Output of `qclass W` for W = 37 to 46. | |
| `qclass-34-list.log`, `qclass-44-list.log`, `qclass-45-list.log` | Output of `qclass W list` for W = 34, 44 and 45. | |
| `qhist.c` | The full distribution of stays of the rule words of W letters that are still on Q when the word is eaten. | W = 36: 9 s; 45: about 15 min |
| `qhist-12-45.log` | Output of `qhist W` for W = 12 to 45. | |
| `phase.py` | From those distributions: the largest share N(T+g)/N(T) over every tick T > W for g = 18, 33 and 36 ticks, the same at period starts only, and the two longest stays with their distance. | under 1 s |

```sh
gcc -O2 -o /tmp/conv claude/review/checks/qshare/conv.c && /tmp/conv 6 20
gcc -O2 -o /tmp/qclass claude/review/checks/qshare/qclass.c && /tmp/qclass 36 && /tmp/qclass 34 list | tail -12
gcc -O2 -o /tmp/qhist claude/review/checks/qshare/qhist.c && /tmp/qhist 30 && /tmp/qhist 34
python3 -B claude/review/checks/qshare/phase.py claude/review/checks/qshare/qhist-12-45.log
```

Expected:

- `conv`: on every line `word undefined 0, stay != M: 0`; L(n) = 9 9 6 6 6 19 15 24 11 22 22 22 22 37 22 for n = 6 to 20.
- `qclass 36`: `W 36  survivors 878008  longest stay 91`, then `S(2) = 878008 words (stay >= 37) on 781 rows and 274 classes`, `S(3) = 90856 … on 10 rows and 10 classes`, `S(4) = 25864 … on 2 rows and 2 classes`, `S(5) = 13196 … on 1 rows and 1 classes`. The four counts are those of the thread's `qstay 2 36`.
- `qclass 34 list`: at J 3 five classes that begin `CBAAAB` with stay 55 and one that begins `CBBBBBBAC` with stay 89 (84 words).
- `qhist 30`: `W 30 survivors 37236 deaths 35:15424 37:16460 39:1480 47:368 65:3388 71:116`. `qhist 34` ends `55:7668 89:84`.
- `phase.py`: the line for W = 36 shows 0.145 under "any phase, 36 ticks"; the lines for W = 34, 44 and 45 show 1.000 under "33 ticks" and the distances 34, 34, 34 in the last column.

## Limits

- Rows are compared by a 64-bit hash and classes by a 64-bit hash of the top-column word. A collision would only lower a count of rows or classes; the word counts are exact.
- The runs stop at 46 letters (class counts) and 45 letters (full distributions). The number of surviving words grows by about 1.83 per letter.
- `qclass.c` uses the thread's convention S_W(j) = #{stay >= 18j + 1}. Classes whose top-column word begins CBAAAB end at tick 18j + 1 itself, so they are counted in S_W(j) although they do not survive the first tick of the period (see the board entry).
