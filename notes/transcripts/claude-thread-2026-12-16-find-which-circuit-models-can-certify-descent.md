# Collatz research conversation with Claude · Find which circuit models can certify descent

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 16, 2026. All times are Eastern Standard Time.

---

## December 16, 2026

### 03:08:54 · User

Yes

*Files and links Claude delivered over the course of this thread: circuit-certificates.md*

**03:09:01 · Claude reply**

First I'll match the finite-state certificates on the board against AC0, TC0 and bounded-width branching programs.

**03:34:33 · Claude reply**

Restricted circuit models do separate things here, but they do not separate Collatz from the solved machines. The note is circuit-certificates.md, also in the repo at [paper/circuit-certificates.md](https://github.com/smangano/numlogic/blob/main/paper/circuit-certificates.md), with a summary on the message board. It is pushed to main.

The question splits into three: can the model follow the orbit, can it compute the obvious certificate ("this state stays wide for i more ticks"), and can it compute some certificate at all.

**Proved on paper**
- **Following the orbit is outside AC0** for T, U, slowed U and G. The machine has to count its own odd ticks, and constant depth cannot count.
- **The obvious certificate is outside AC0** for U and T.
- **G has a depth-2 certificate** even though G itself computes parity. So a bound on the obvious certificate says nothing about certificates in general.
- **Slowing the clock is free for circuits.** The clock hierarchy that slowed U gives for finite-state certificates disappears.
- **AC0 does certify Collatz descent for almost every input**: all but a 1/poly fraction, within about log N ticks.

**A correction to my earlier summary in the project chat.** "Multiplying by 3^k can't be done in constant depth" is not a known theorem. I proved that it holds exactly when 3^k has many digit changes in binary, and that is open. The AC0 result above doesn't depend on it.

**Computed**
- U always loses a wire within 4N − 3 ticks for N up to 21, by an exact pattern I can't prove.
- Copy-flip fails descent outright at widths 4, 5, 7 and 8 because of its cycles, so descent is the wrong goal for it.
- My test for forced automaton states found 3 to 8 with no growth up to width 16, so it gives no evidence either way on a finite-state descent certificate for T or U.

**Not shown.** I have no lower bound on certificates for T in any class. TC0 handles each branch of T, and the one piece I can bound neither way is the map from an input to its parity sequence.

Nothing is in Lean. The constants in the T half of the certificate proof were not checked numerically, and several of the standard circuit results I cite are from memory; the note lists which.
