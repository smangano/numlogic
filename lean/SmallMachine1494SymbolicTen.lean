import SmallMachine1494SymbolicRecord
import SmallMachine1494FreeWitness

/-!
# The 588-tick control word has all first-crossing gaps at most ten

Replay the high rows directly. The counter d is the number of ticks
left for the next threshold after k records. It resets only at the
first crossing. A failed width check or an exhausted counter rejects
the replay, as does stopping partway through a gap. The maximum gap D
is a parameter so that other control words can reuse the checker.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494FreeWitness
open SmallMachine1494Lift

private def crossings (D : Nat) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, x, k, d => if d = D then some (k, x) else none
  | _+1, _, _, _, 0 => none
  | t+1, u, x, k, d+1 =>
    if x < 2^115 ∧ x < 2^(k+1) then
      let y := padded 115 (state (low u)) x / 2
      if 2^(k+1) ≤ y then crossings D t (u/2) y (k+1) D
      else crossings D t (u/2) y k d
    else none

private theorem crossings_sound {D t u x k d K z : Nat}
    (ok : crossings D t u x k d = some (K, z)) (budget : d ≤ D)
    (atRecord : d = D → Record D k x)
    (finish : ∀ y, Within (2^(k+1)) d x y → Record D (k+1) y) :
    Record D K z := by
  induction t generalizing u x k d with
  | zero =>
    rw [crossings] at ok
    split at ok
    · cases ok
      exact atRecord (by assumption)
    · contradiction
  | succ t ih =>
    cases d with
    | zero => simp [crossings] at ok
    | succ d =>
      rw [crossings] at ok
      split at ok
      · rename_i fits
        rw [padded_eq _ _ _ fits.1] at ok
        dsimp only at ok
        have step := admissible (state (low u)) x
        split at ok
        · rename_i high
          have hit := finish _ (.step fits.2 step (.hit high))
          exact ih ok (Nat.le_refl _) (fun _ => hit) (fun _ => .next hit)
        · exact ih ok (by omega) (by intro; omega)
            (fun _ h => finish _ (.step fits.2 step h))
      · contradiction

/-- Replay t control bits of u, least significant first, from high row 1. -/
def replayRecords (D t u : Nat) : Option (Nat × Nat) :=
  crossings D t u 1 0 D

theorem replayRecords_sound {D t u K z : Nat}
    (ok : replayRecords D t u = some (K, z)) : Record D K z :=
  crossings_sound (t := t) (u := u) (k := 0) (x := 1) (d := D)
    ok (Nat.le_refl _) (fun _ => .base) (fun _ => .next .base)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem checked : replayRecords 10 588 choices = some (114, target / 2) := by
  decide +kernel

/-- One genuine chain of 114 records with at most ten ticks per gap. -/
theorem record114 : Record 10 114 (target / 2) :=
  replayRecords_sound checked

end SmallMachine1494Symbolic
