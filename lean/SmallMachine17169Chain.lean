import SmallMachine17169First
import SmallMachine17169Last
import SmallMachine17169Product
import SmallMachine17169Preimage

/-!
# Eleven comparisons, with a separate check at every stage

Build small readers by minimizing the product, then validate the result
against the actual two-tick dynamics. Any failed check returns none.
-/

namespace SmallMachine17169
open SmallMachineSlow SmallMachinePump Preimage

def extendReader (d : Rows) : Option Rows :=
  let e := first.rows.toArray
  let (points, raw) := productRows e d
  let (a, label) := minimize raw
  let w : Witness := ⟨points, raw, label⟩
  if w.check e d a then some a else none

/-- After n extensions the reader covers n+1 equal comparisons. -/
def chain : Nat → Option Rows
  | 0 => some first.rows.toArray
  | n+1 => (chain n).bind extendReader

private theorem extend_sound (d a : Rows) (h : extendReader d = some a)
    (x : Nat) (he : first.read 0 x = true) (hd : read d 0 (run 17169 x 2) = true) :
    read a 0 x = true := by
  unfold extendReader at h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    exact Witness.sound ok x ((read_list first _ _).trans he) hd
  · contradiction

private theorem later (x n : Nat) :
    score (run 17169 x (4+2*n)) ≤ score (run 17169 x 4) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.le_trans (nonincrease x _ (by omega)) ih

theorem chain_sound (n : Nat) (a : Rows) (h : chain n = some a) (x : Nat)
    (eq : score (run 17169 x (4+2*n)) = score (run 17169 x 2)) :
    read a 0 (run 17169 x 2) = true := by
  induction n generalizing a x with
  | zero =>
    rw [chain] at h
    cases h
    rw [read_list]
    exact first_sound x eq
  | succ n ih =>
    rw [chain] at h
    cases prev : chain n with
    | none => rw [prev] at h; contradiction
    | some d =>
      rw [prev] at h
      have firstEq : score (run 17169 x 4) = score (run 17169 x 2) :=
        Nat.le_antisymm (step_two x) (eq ▸ later x (n+1))
      apply extend_sound d a h _ (first_sound x firstEq)
      apply ih _ prev
      rw [← run_add, ← run_add, show 2 + (4+2*n) = 4+2*(n+1) by omega, eq]
      exact firstEq.symm

/-- The only large finite check needed for the cycle classification. -/
def allLayers : Prop := chain 10 = some lastReader.rows.toArray

instance : Decidable allLayers := by unfold allLayers; infer_instance

theorem plateau_of_check (h : allLayers) (x : Nat)
    (eq : score (run 17169 x 24) = score (run 17169 x 2)) :
    run 17169 x 2 ∈ [0,15,27,30,54,60,108] := by
  apply last_sound
  rw [← read_list]
  exact chain_sound 10 _ h x eq

end SmallMachine17169
