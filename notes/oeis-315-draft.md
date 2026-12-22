# OEIS A404024: one tick of scanning machine 315

Submitted by Sal on 22 December 2026 as https://oeis.org/A404024 (under editorial review when recorded). The blocks below are the draft as prepared; the live entry is authoritative.

Paste each block into the matching field at https://oeis.org/Submit.html.
Data and the recurrence were checked against the scanner table for all n < 2^16.

## NAME
a(0) = 0, a(4*u) = 2*a(2*u) for u > 0, and a(4*u+d) = 4*a(u) + 2*(1 - (u mod 2)) + [d = 2] for 1 <= d <= 3.

## DATA
0, 2, 3, 2, 6, 8, 9, 8, 12, 14, 15, 14, 18, 8, 9, 8, 24, 26, 27, 26, 30, 32, 33, 32, 36, 38, 39, 38, 18, 32, 33, 32, 48, 50, 51, 50, 54, 56, 57, 56, 60, 62, 63, 62, 66, 56, 57, 56, 72, 74, 75, 74, 78, 32, 33, 32, 36, 38, 39, 38, 66, 32, 33, 32, 96, 98, 99

## OFFSET
0,2

## COMMENTS
Output of a 3-state sequential (Mealy) machine reading the binary expansion of n from the least significant bit, continuing into the leading zeros, with the first emitted bit discarded. From state 0: reading 0 emits 1 and goes to state 1; reading 1 emits 0 and goes to state 2. From state 1: reading 0 emits 0 and stays in state 1; reading 1 emits 1 and goes to state 0. From state 2: either bit emits 0 and goes to state 0.
This is an iterated finite automaton in the sense of Wolfram (2003), modified so that the word may grow: the binary length of a(n) is that of n or one more.
a(n) is odd if and only if n == 2 (mod 4).
The only fixed point is 0. All other periodic points have period 2: for each m >= 1, a exchanges floor(3*4^m/5) and floor(9*4^m/10), whose base-4 expansions are the length-m prefixes of 2121... and 3212... (cf. A037489, A151754). This classification is formally verified in Lean 4 (see Links).
Every trajectory n, a(n), a(a(n)), ... reaches 0 or one of these 2-cycles; a Lean 4 proof is in the repository (see Links).

## FORMULA
a(4*u) = 2*a(2*u).
a(4*u+1) = a(4*u+3) = 4*a(u) + 2*(1 - (u mod 2)).
a(4*u+2) = a(4*u+1) + 1.
a(a(floor(3*4^m/5))) = floor(3*4^m/5) for m >= 1.

## EXAMPLE
n = 12 is 1100 in binary. Reading the bits 0, 0, 1, 1, 0, 0 (low end first, then two leading zeros) the machine emits 1, 0, 1, 0, 0, 1. Discarding the first emission leaves 0, 1, 0, 0, 1 from the low end, that is 10010 in binary, so a(12) = 18.
a(9) = 14 and a(14) = 9 (base 4: 21 and 32).

## LINKS
Salvatore R. Mangano, <a href="https://github.com/smangano/numlogic">numlogic</a>, GitHub repository (Lean 4 files lean/SmallMachine315Classification.lean and lean/SmallMachine315Price.lean; note notes/315-independent.md).
Stephen Wolfram, <a href="https://www.stephenwolfram.com/publications/iterated-finite-automata/">Iterated Finite Automata</a>, 2003.

## MATHEMATICA
a[0] = 0; a[n_] := a[n] = If[Mod[n, 4] == 0, 2 a[n/2], With[{u = Quotient[n, 4]}, 4 a[u] + 2 (1 - Mod[u, 2]) + Boole[Mod[n, 4] == 2]]]; Array[a, 67, 0]

## PROG
(PARI) a(n) = if(n==0, 0, if(n%4==0, 2*a(n/2), 4*a(n\4) + 2*(1-(n\4)%2) + (n%4==2)));
(Python)
def a(n):
    if n == 0: return 0
    if n % 4 == 0: return 2*a(n//2)
    u, d = divmod(n, 4)
    return 4*a(u) + 2*(1 - u % 2) + (d == 2)
print([a(n) for n in range(67)])

## CROSSREFS
Cf. A037489, A151754 (periodic points).

## KEYWORD
nonn,base,easy,look

## AUTHOR
Salvatore R. Mangano, Dec 22 2026

## Caveats on the draft (not part of the entry)
- The last COMMENTS line (every trajectory reaches a cycle) rests on SmallMachine315Price.lean, committed today and not yet independently rebuilt by Codex. Delete that line, or change it to "Conjecture:", if you submit before the rebuild.
- Only the Python program was run. The Mathematica and PARI one-liners are direct transcriptions and were not executed here.
- A037489 and A151754 are the identifications recorded in PRIOR_ART.md; I did not re-read those entries.
- "look" is optional; editors sometimes remove it.
