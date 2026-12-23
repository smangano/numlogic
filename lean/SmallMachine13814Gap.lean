import SmallMachine13814Barrier

/-!
# Comparing a remainder to the stacked W word

Claude's gap argument for 13814, with agreement capped at the barrier.
The ten low cells of the infinite reference word are Wᵢ followed by
Wᵢ₊₃, read low end first. The reference scan repeats every ten cells.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

private def reference (i : Phase) : Pair := (i, W i + 32 * W (i+3))

private def refBit (i : Phase) (j : Nat) : Bit := wire (reference i) (j%10)

/-- State on entry to cell j of the reference word. -/
def refState (i : Phase) (j : Nat) : State := atCell (reference i) (j%10)

private theorem state_mod (i : Phase) (j : Nat) : refState i (j%10) = refState i j := by
  simp [refState]

set_option maxHeartbeats 0 in
private theorem ref_next (i : Phase) (j : Nat) :
    refState i (j+1) = next 13814 (refState i j) (refBit i j) := by
  have check : ∀ k : Phase, ∀ t : Fin 10,
      refState k (t.val+1) = next 13814 (refState k t.val) (refBit k t.val) := by
    decide +kernel
  have h := check i ⟨j%10, by omega⟩
  dsimp only [refState, refBit] at h ⊢
  rw [show (j%10+1)%10 = (j+1)%10 by omega, Nat.mod_mod] at h
  exact h

set_option maxHeartbeats 0 in
private theorem ref_out (i : Phase) (j : Nat) :
    (refBit (i+1) j).val = out 13814 (refState i (j+1)) (refBit i (j+1)) := by
  have check : ∀ k : Phase, ∀ t : Fin 10,
      (refBit (k+1) t.val).val =
        out 13814 (refState k (t.val+1)) (refBit k (t.val+1)) := by
    decide +kernel
  have h := check i ⟨j%10, by omega⟩
  dsimp only [refState, refBit] at h ⊢
  rw [show (j%10+1)%10 = (j+1)%10 by omega, Nat.mod_mod] at h
  exact h

set_option maxHeartbeats 0 in
private theorem ref_frozen {p : Pair} {j : Nat} (f : Frozen p j) :
    refBit p.1 j = 1 ∧ (refState p.1 j = 1 ∨ refState p.1 j = 2) := by
  have check : ∀ k : Phase, ∀ t : Fin 10, (k.val+t.val)%2 = 1 →
      refBit k t.val = 1 ∧ (refState k t.val = 1 ∨ refState k t.val = 2) := by
    decide +kernel
  unfold Frozen at f
  have h := check p.1 ⟨j%10, by omega⟩ (by dsimp; omega)
  simpa only [refState, refBit, Nat.mod_mod] using h

private def Agrees (p : Pair) (n : Nat) : Prop :=
  ∀ j < n, wire p j = refBit p.1 j

private theorem agree_state {p : Pair} {n : Nat} (a : Agrees p n) :
    atCell p n = refState p.1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [atCell_succ, ref_next, a n (by omega), ih (fun j hj => a j (by omega))]

private def common (p : Pair) : Nat → Nat
  | 0 => 0
  | n+1 => if common p n = n ∧ wire p n = refBit p.1 n then n+1 else common p n

/-- Distance from the first disagreement to the barrier, or zero if all
cells strictly below the barrier agree. -/
def gap (p : Pair) (b : Nat) : Nat := b - common p b

private theorem common_spec (p : Pair) (b : Nat) :
    common p b ≤ b ∧ Agrees p (common p b) ∧
    (common p b < b → wire p (common p b) ≠ refBit p.1 (common p b)) := by
  induction b with
  | zero => simp [common, Agrees]
  | succ n ih =>
    obtain ⟨le, a, miss⟩ := ih
    rw [common]
    split
    next h =>
      obtain ⟨e, eq⟩ := h
      rw [e] at a
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      by_cases h : j = n
      · exact h ▸ eq
      · exact a j (by omega)
    next h =>
      refine ⟨by omega, a, ?_⟩
      intro _ he
      by_cases e : common p n = n
      · rw [e] at he
        exact h ⟨e, he⟩
      · exact miss (by omega) he

private theorem common_ge {p : Pair} {b n : Nat} (hn : n ≤ b) (a : Agrees p n) :
    n ≤ common p b := by
  by_cases e : common p b < n
  · exact False.elim ((common_spec p b).2.2 (by omega) (a _ e))
  · omega

private theorem first_free {p : Pair} {b : Nat} (hb : Barrier p b)
    (h : common p b < b) : ¬ Frozen p (common p b) := by
  intro f
  exact (common_spec p b).2.2 h ((hb.2.2 _ h f).trans (ref_frozen f).1.symm)

/-- The free cell of first disagreement emits its reference bit, and
the following frozen emission agrees too, if it lies below the barrier
or if the scanner arrives at the barrier in state B. -/
private theorem transmitted {p : Pair} {b : Nat} (hb : Barrier p b) (j : Nat)
    (le : j ≤ common p b)
    (lt : j+1 < b ∨ (j+1 = b ∧ atCell p b = 1)) :
    wire (step p) j = refBit (step p).1 j := by
  have st := cell_states (j := j+1) hb (by omega)
  apply Fin.ext
  rw [wire_step]
  by_cases f : Frozen p (j+1)
  · rw [(ref_frozen ((frozen_step p j).mpr f)).1]
    rcases lt with lt|⟨e,arr⟩
    · rw [hb.2.2 _ lt f]
      rcases st.1 f with h|h <;> rw [h] <;> decide
    · rw [e, arr, hb.2.1]
      decide
  · have hj : j+1 ≤ common p b := by
      by_cases e : j = common p b
      · have free := first_free hb (by omega)
        rw [← e] at free
        exact False.elim (f ((frozen_succ p j).mpr free))
      · omega
    have same : atCell p (j+1) = refState p.1 (j+1) :=
      agree_state (fun k hk => (common_spec p b).2.1 k (by omega))
    change _ = (refBit (p.1+1) j).val
    rw [ref_out, ← same]
    have constant : ∀ s : State, ∀ x y : Bit, s = 0 ∨ s = 1 →
        out 13814 s x = out 13814 s y := by decide
    exact constant _ _ _ (st.2 f)

/-- For a C tick, the new cap is one cell lower. Only emissions
strictly below the old barrier are needed for this estimate. -/
theorem gap_C {p : Pair} {b : Nat} (hb : Barrier p b) (_arr : atCell p b = 2) :
    gap (step p) (b-1) ≤ gap p b - 2 := by
  have a : Agrees (step p) (min (common p b + 1) (b-1)) := by
    intro j hj
    exact transmitted hb j (by omega) (Or.inl (by omega))
  have := common_ge (b := b-1) (by omega) a
  unfold gap
  omega

/-- For a B tick moving the barrier up one cell, the old barrier
also emits the correct bit. -/
theorem gap_B {p : Pair} {b : Nat} (hb : Barrier p b) (arr : atCell p b = 1)
    (_hn : Barrier (step p) (b+1)) : gap (step p) (b+1) ≤ max (gap p b) 1 := by
  have a : Agrees (step p) (min (common p b + 1) b) := by
    intro j hj
    have le : j+1 ≤ b := by omega
    exact transmitted hb j (by omega) ((Nat.lt_or_eq_of_le le).imp_right (fun e => ⟨e, arr⟩))
  have := common_ge (b := b+1) (by omega) a
  unfold gap
  omega

/-- At gap one, the single flipped free bit swaps the B and C arrivals. -/
theorem gap_arrival {p : Pair} {b : Nat} (hb : Barrier p b) (small : gap p b ≤ 1) :
    atCell p b = if gap p b = 0 then refState p.1 (b%10)
      else if refState p.1 (b%10) = 1 then 2 else 1 := by
  obtain ⟨le,a,miss⟩ := common_spec p b
  rw [state_mod]
  unfold gap at small ⊢
  split
  next h =>
    have e : common p b = b := by omega
    rw [e] at a
    exact agree_state a
  next h =>
    have e : b = common p b + 1 := by omega
    have free := first_free hb (by omega)
    have st := (cell_states hb le).2 free
    rw [e, atCell_succ, ref_next, ← agree_state a]
    have flip : ∀ s : State, ∀ x y : Bit, s = 0 ∨ s = 1 → x ≠ y →
        next 13814 s x = if next 13814 s y = 1 then 2 else 1 := by decide
    exact flip _ _ _ st (miss (by omega))

private theorem last_cell {p : Pair} {b : Nat} (small : gap p (b+1) ≤ 1) :
    gap p (b+1) = 0 ↔ wire p b = refBit p.1 b := by
  obtain ⟨le,a,miss⟩ := common_spec p (b+1)
  unfold gap at small ⊢
  constructor
  · intro z
    exact a b (by omega)
  · intro same
    by_cases e : common p (b+1) = b
    · have h := miss (by omega)
      rw [e] at h
      exact False.elim (h same)
    · omega

/-- On B arrival, the actual emission one cell above the barrier copies
the input bit. The reference emits one if the old gap was zero and
zero if it was one. This comparison decides the entire new gap. -/
theorem gap_exact {p : Pair} {b : Nat} (hb : Barrier p b) (arr : atCell p b = 1)
    (hn : Barrier (step p) (b+1)) (small : gap p b ≤ 1) :
    gap (step p) (b+1) = if wire p (b+1) = 1 then gap p b else 1 - gap p b := by
  have ns : gap (step p) (b+1) ≤ 1 := Nat.le_trans (gap_B hb arr hn) (by omega)
  have eq := last_cell ns
  have copy : ∀ x : Bit, out 13814 (next 13814 1 0) x = x.val := by decide
  rw [Fin.ext_iff, wire_step, atCell_succ, arr, hb.2.1, copy] at eq
  have r : (refBit (step p).1 b).val = 1 - gap p b := by
    have atB := gap_arrival hb small
    rw [arr, state_mod] at atB
    obtain ⟨f,s⟩ := ref_frozen hb.1
    change (refBit (p.1+1) b).val = _
    rw [ref_out, ref_next, f]
    have emit : ∀ x : Bit, out 13814 (next 13814 1 1) x = 1 ∧
        out 13814 (next 13814 2 1) x = 0 := by decide
    rcases s with e|e
    · rw [e] at atB
      rw [e, (emit _).1]
      rw [if_pos (show (1 : State) = 1 by rfl)] at atB
      split at atB
      · omega
      · contradiction
    · rw [e] at atB
      rw [e, (emit _).2]
      rw [if_neg (show (2 : State) ≠ 1 by decide)] at atB
      split at atB
      · contradiction
      · omega
  rw [r] at eq
  have table : ∀ x y z : Bit, (x.val = 0 ↔ z.val = 1 - y.val) →
      x.val = if z = 1 then y.val else 1 - y.val := by decide
  exact table ⟨_, Nat.lt_succ_of_le ns⟩ ⟨_, Nat.lt_succ_of_le small⟩ _ eq

end SmallMachine13814.Sync
