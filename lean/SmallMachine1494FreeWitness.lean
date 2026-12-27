import SmallMachine1494Free

/-!
# A 116-bit controlled row from seed 2

The search is Claude's beam.cpp in claude/review/checks/rigidity/pairs,
with arguments 2 116 2000 650 1. Ties may give different paths on other
platforms. Here the control word specifies the chosen low bits themselves,
with the earliest choice in the least significant position, instead of
the search's flip flags.
The kernel checks this particular path without relying on the search.
-/

namespace SmallMachine1494FreeWitness
open SmallMachineSlow SmallMachine1494Exchange

/-- Structural recursion makes the base-six scan easy to evaluate.
At the end of the padded input, retain both output bits of the flush. -/
private def padded : Nat → State → Nat → Nat
  | 0, q, _ => flush 1494 q
  | n+1, q, x =>
    if x = 0 then flush 1494 q
    else out 1494 q (low x) + 2 * padded n (next 1494 q (low x)) (x/2)

private theorem padded_eq (n : Nat) (q : State) (x : Nat) (fits : x < 2^n) :
    padded n q x = scan 1494 q x := by
  induction n generalizing q x with
  | zero =>
    have : x = 0 := by omega
    rw [this, scan_zero, padded]
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    by_cases zero : x = 0
    · rw [zero, padded, if_pos rfl, scan_zero]
    rw [padded, if_neg zero, scan_step (by decide : Flushes 1494), ih _ _ (by omega)]

/-- Use one bit of u before each tick. An oversized input is a failed
certificate, so truncating a row can never produce a successful replay. -/
def replay : Nat → Nat → Nat → Option Nat
  | 0, _, x => some x
  | t+1, u, x =>
    let w := 2 * (x/2) + u%2
    if w < 2^116 then replay t (u/2) (padded 116 0 w / 2) else none

theorem replay_sound {t u x y : Nat} (ok : replay t u x = some y) :
    Reach 1 0 1 x y := by
  induction t generalizing u x with
  | zero =>
    rw [replay, Option.some.injEq] at ok
    subst y
    exact .refl
  | succ t ih =>
    rw [replay] at ok
    split at ok
    · rename_i fits
      rw [padded_eq _ _ _ fits] at ok
      have first : Reach 1 0 1 x (2 * (x/2) + u%2) :=
        Reach.choose .refl (by omega)
      exact first.tick.trans (ih ok)
    · contradiction

def choices : Nat :=
  0x7a985c5fca6fd1f63f188b3c34f69b65683d24450a5303c6e8e3a4e314548eb7589dafb5afd490da3fd68053a8a684a47495957c35f8f8ac514adab31ee4978dc4e5267d10ee1099ef2

def target : Nat := 75768730554478588594621982024221557

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem replay_588 : replay 588 choices 2 = some target := by decide +kernel

theorem reaches : Reach 1 0 1 2 target := replay_sound replay_588

theorem width : 2^115 ≤ target ∧ target < 2^116 := by decide

theorem parity_through_115 {N d : Nat} {Q : Type} {R : Reader 1 Q}
    (ceiling : d ≤ 115) (safe : R.Safe N d) : R.state 0 ≠ R.state 1 :=
  (SmallMachine1494Free.from_zero.trans reaches).forces (by decide) (by decide)
    (Nat.two_pow_pos N) width.1 (Nat.le_refl _) ceiling safe

end SmallMachine1494FreeWitness
