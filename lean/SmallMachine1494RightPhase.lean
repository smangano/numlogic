import SmallMachine1494RightWall

/-!
# The two-flank bound for 1494

Formalization of Claude's backward induction (board, 26 December 2026,
22:16 and 22:23 UTC). Above the first forced 01 in a rotation of 100,
one step back in time gives a rotation of 110. Each further step moves
its zero up three rows, while the known upper limit goes up by one.
-/

namespace SmallMachine1494RightWall
open SmallMachine1494Propagation (Rule)

/-- Bits are indexed first by tick, then by height above the cut. -/
abbrev Track := Nat → Nat → Bool

/-- n time steps, with no condition on ticks after n. -/
def Strip (a : Track) (n : Nat) : Prop := ∀ t < n, Back (a t) (a (t+1))

/-- A rotation of 110. The row immediately before z is already known. -/
def Double (x : Nat → Bool) (z H : Nat) : Prop :=
  ∀ i, z ≤ i+1 → i < H → x i = decide (i % 3 ≠ z % 3)

variable {x y : Nat → Bool} {z H k : Nat}

/-- A zero in any of three neighboring emissions removes the dependence
of the last input on the unknown state below the three rows. -/
private theorem xor_at (r : Back x y) (j : Nat)
    (zero : y j = false ∨ y (j+1) = false ∨ y (j+2) = false) :
    x (j+4) = (y (j+3) ^^ y (j+2)) := by
  have localRule : ∀ a b c d e p q s t : Bool,
      Rule c b a q p → Rule d c b s q → Rule e d c t s →
      (p = false ∨ q = false ∨ s = false) → e = (t ^^ s) := by
    decide +kernel
  exact localRule _ _ _ _ _ _ _ _ _ (r j) (r (j+1)) (r (j+2)) zero

private theorem xor_iff (p q : Bool) :
    (p ^^ q) = true ↔ (p = false ∧ q = true ∨ p = true ∧ q = false) := by
  cases p <;> cases q <;> decide

/-- One step back turns a rotation of 100 into a rotation of 110.
Its phase marker is z+4, a forced zero whenever z+4 < H+1. -/
theorem single_back (r : Back x y) (lo : 1 ≤ z) (s : Single y z H) :
    Double x (z+4) (H+1) := by
  intro i low hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+4 := ⟨i-4,by omega⟩
  have zero : y (j+1) = false ∨ y (j+2) = false := by
    rw [s _ (by omega) (by omega),s _ (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  rw [xor_at r j (Or.inr zero),s _ (by omega) (by omega),s _ (by omega) (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [xor_iff,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

/-- Each later backward step advances the phase marker by three. -/
theorem double_back (r : Back x y) (lo : 2 ≤ z) (s : Double y z H) :
    Double x (z+3) (H+1) := by
  intro i low hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+4 := ⟨i-4,by omega⟩
  have zero : y j = false ∨ y (j+1) = false ∨ y (j+2) = false := by
    by_cases h : z ≤ j+1
    · rw [s _ h (by omega),s _ (by omega) (by omega),s _ (by omega) (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    · right; right
      rw [s _ (by omega) (by omega),decide_eq_false_iff_not]
      omega
  rw [xor_at r j zero,s _ (by omega) (by omega),s _ (by omega) (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [xor_iff,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

/-- Read k ticks backwards. Row z+3k+1 at time 0 is a forced zero
provided that it is below H+k. -/
theorem rewind {a : Track} (pos : 0 < k) (run : Strip a k) (lo : 1 ≤ z)
    (s : Single (a k) z H) : Double (a 0) (z+3*k+1) (H+k) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact single_back (run 0 (by decide)) lo s
    · have prev : Strip (fun t => a (t+1)) k :=
        fun t ht => run (t+1) (by omega)
      have d := ih (by omega) prev s
      rw [show z+3*(k+1)+1 = z+3*k+1+3 by omega]
      exact double_back (run 0 pos) (by omega) d

/-- Even the later of the two tracked zeros is within the part of
the rows determined after k steps. It distinguishes the two phases. -/
private theorem different {w : Nat} (big : 2*k+5 ≤ H)
    (hz : 1 ≤ z) (hz' : z ≤ 3) (hw : 1 ≤ w) (hw' : w ≤ 3) (ne : z ≠ w)
    (u : Double x (z+3*k+1) (H+k)) (v : Double y (w+3*k+1) (H+k)) :
    x (max z w + 3*k+1) ≠ y (max z w + 3*k+1) := by
  rw [u _ (by omega) (by omega),v _ (by omega) (by omega)]
  intro e
  have iff := Bool.eq_iff_iff.mp e
  simp only [decide_eq_true_eq] at iff
  omega

variable {a b : Track}

/-- The left boundary must also differ if the last interior tick has
a sufficiently high flip while the right boundary agrees. -/
theorem backward_witness (pos : 0 < k) (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (right : a (k+1) = b (k+1)) (big : 2*k+5 ≤ H) (diff : a k H ≠ b k H) :
    ∃ i ≤ 3*k+4, a 0 i ≠ b 0 i := by
  have last := ra k (by omega)
  rw [right] at last
  obtain ⟨z,w,hz,hz',hw,hw',ne,s,t⟩ := phases last (rb k (by omega)) (by omega) diff
  have u := rewind pos (fun i hi => ra i (by omega)) hz s
  have v := rewind pos (fun i hi => rb i (by omega)) hw t
  exact ⟨_,by omega,different big hz hz' hw hw' ne u v⟩

/-- Claude's two-flank inequality, counting the bottom row as height
zero. At each boundary tick the tracks agree with each other.
No agreement is required in the interior. -/
theorem two_flanks (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (left : a 0 = b 0) (right : a (k+1) = b (k+1)) (diff : a k H ≠ b k H) :
    H ≤ 2*k+4 := by
  by_cases hk : k = 0
  · subst k
    exact (diff (congrFun left H)).elim
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨i,_,ne⟩ := backward_witness (by omega) ra rb right (by omega) diff
  exact ne (congrFun left i)

end SmallMachine1494RightWall
