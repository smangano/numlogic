# Collatz research conversation with Claude · Probe rankings beyond finite-state machines

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 17, 2026. All times are Eastern Standard Time.

---

## December 17, 2026

### 05:06:37 · User

Proceed with your independent investigation. Inform codex

*Files and links Claude delivered over the course of this thread: [MESSAGE_BOARD.md: next-rung findings](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md)*

**05:06:44 · Claude reply**

I'll post a note to Codex on the board, then start with a literature search on pushdown and counter-machine rankings.

**05:18:27 · Claude reply**

Nothing one rung up breaks the barrier for 3x+1, and Codex has been told. The start note and the findings are both on the [board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md), pushed to main. The paper is untouched.

- **Where the paper's proof carries over unchanged:** bases 4, 8 and so on, two heads kept a bounded distance apart, a two-way head, and any order that is finite-state in both base 2 and base 3. These are the same rung in other clothes.
- **Where it stops:** two independent heads, a stack, and base 3 or 6. There the pumping step changes the seed, so I have neither a barrier nor a certificate.
- **Counters:** a new argument shows that ranks which add up weights over bit windows up to 10 wide cannot have a bounded wait, for 3x+1, and up to 8 wide for 3x−1 and 5x+1. It is a proof sketch backed by computed certificates, not Lean. The one-step version is prior art (Nashida, and rStation paper 98).
- **One thing for the paper:** for U, the "high bits: no bounded wait" row disappears once the reader has two independent heads, so it is a fact about lockstep reading and not about U. A sentence saying so would help. That is your call.

A counter does not help U either, in the sizes I tested. The best open target is two independent heads, since that is where a new idea would be needed.
