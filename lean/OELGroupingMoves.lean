import OELGrouping

/-!
# Identifying exact width changes from scanner and reader states

Reading the final one and flushing may produce zero. In that case
the preceding output bit must be one. Under this local condition each
earlier input bit contributes one bit to raw output width. The first
output bit is discarded, so check lengths zero and one directly.
-/

namespace OELGrouping
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last)

variable {m : Nat}

def MoveCheck (c : Nat) (R : Reader m) (mv : Fin m → Int)
    (pairs : List (State × Fin m)) : Prop :=
  Flushes c ∧ (∀ q b, scan c (next c q b) 1 = 0 → out c q b = 1) ∧
  mv (last R R.root 0) = gain c 0 ∧ mv (last R R.root 1) = gain c 1 ∧
  (∀ b, (next c 0 b, R.step R.root b) ∈ pairs) ∧
  ∀ s ∈ pairs, mv (R.step s.2 1) = (width (scan c s.1 1) : Int) - 2 ∧
    ∀ b, (next c s.1 b, R.step s.2 b) ∈ pairs

instance (c : Nat) (R : Reader m) (mv : Fin m → Int) (pairs : List (State × Fin m)) :
    Decidable (MoveCheck c R mv pairs) := by unfold MoveCheck; infer_instance

variable {c : Nat} {R : Reader m} {mv : Fin m → Int} {pairs : List (State × Fin m)}

private theorem MoveCheck.suffix (h : MoveCheck c R mv pairs) (x : Nat) (hx : 0 < x)
    (q : State) (u : Fin m) (hs : (q, u) ∈ pairs) :
    (x ≠ 1 → 0 < scan c q x) ∧
    mv (last R u x) = (width (scan c q x) : Int) - width x - 1 := by
  induction x using Nat.strongRecOn generalizing q u with
  | ind x ih =>
    obtain ⟨finish, step⟩ := h.2.2.2.2.2 _ hs
    by_cases h1 : x = 1
    · subst x
      refine ⟨fun hn => False.elim (hn rfl), ?_⟩
      rw [last, if_neg (by decide), show 1 / 2 = (0 : Nat) by decide, last, if_pos rfl,
        show low 1 = 1 by decide, show width 1 = 1 by decide +kernel]
      dsimp only at finish
      omega
    obtain ⟨pos, eq⟩ := ih (x/2) (by omega) (by omega)
      (next c q (low x)) (R.step u (low x)) (step (low x))
    have recEq := scan_step h.1 q x
    have outBit : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have shift : scan c q x / 2 = scan c (next c q (low x)) (x/2) := by omega
    have nonempty : 0 < scan c q x := by
      by_cases short : x / 2 = 1
      · rw [short] at recEq
        by_cases gone : scan c (next c q (low x)) 1 = 0
        · have := h.2.1 q (low x) gone
          omega
        · omega
      · have := pos short
        omega
    refine ⟨fun _ => nonempty, ?_⟩
    rw [last, if_neg (by omega), width.eq_1 (scan c q x), if_neg (by omega),
      shift, width.eq_1 x, if_neg (by omega)]
    omega

theorem MoveCheck.sound (h : MoveCheck c R mv pairs) (x : Nat) :
    mv (last R R.root x) = gain c x := by
  by_cases h0 : x = 0
  · subst x
    exact h.2.2.1
  by_cases h1 : x = 1
  · subst x
    exact h.2.2.2.1
  have eq := (h.suffix (x/2) (by omega) _ _ (h.2.2.2.2.1 (low x))).2
  rw [last, if_neg h0, gain, tick_step h.1, width.eq_1 x, if_neg h0]
  omega

end OELGrouping
