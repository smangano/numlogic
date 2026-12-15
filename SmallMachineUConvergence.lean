import SmallMachineUFront
import SmallMachineUSparse

/-!
# Global convergence of the alternative five-state machine

Theorem `bounded_time` gives an explicit deadline depending only on the
initial bit length. `width_cap` bounds every iterate, including all
transient growth. The rule is exactly SmallMachineFiveArithmetic.rule true.
-/

namespace SmallMachineU
open SmallMachineRegular

variable {x : Nat}

theorem growth_bound (hx : 0 < x) (t : Nat) :
    width (orbit x t) ≤ width x + t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [orbit]
    have := width_step (orbit_pos hx t)
    omega

/-- At the moving reference's arrival, the number of available even
positions equals one plus the number of odd ticks so far. -/
theorem arrival {k : Nat} (hw : width x = k+1) :
    Sparse (orbit x k) ∧ Fits (ones x k+1) (orbit x k) := by
  have hx : 0 < x := width_pos.mp (by omega)
  have eq : width (orbit x k) = 2*ones x k+1 := by
    have := clock hx k; omega
  exact ⟨alternating x k hw,fun _ i => (top _ _ eq).2 _ (by omega)⟩

theorem bounded_time (hx : 0 < x) :
    ∃ t, t + 1 ≤ width x * (width x + 2) ∧ orbit x t = 1 := by
  let k := width x - 1
  have hw : width x = k+1 := by have := width_pos.mpr hx; unfold k; omega
  have s := (arrival hw).1
  have fit : Fits (width x) (orbit x k) := by
    have le : ones x k + 1 ≤ width x := by
      have := growth_bound hx k
      have := clock hx k
      omega
    exact fun i hi => (arrival hw).2 i (Nat.le_trans le hi)
  obtain ⟨t,ht,hit⟩ := s.time (orbit_pos hx k) fit
  refine ⟨k+t,?_,by rw [orbit_add,hit]⟩
  rw [Nat.mul_succ (width x) (width x + 1)]
  omega

theorem convergence (x : Nat) (hx : 0 < x) :
    ∃ t, orbit x t = 1 := by
  obtain ⟨t,_,hit⟩ := bounded_time hx
  exact ⟨t,hit⟩

theorem trivial_cycle : U 1 = 2 ∧ U 2 = 1 := by decide +kernel

theorem Sparse.width_pairs (h : Sparse x) (hx : 0 < x) (i : Nat) :
    width (orbit x (2*i)) ≤ width x := by
  induction i generalizing x with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Nat.mul_succ,Nat.add_comm,orbit_add]
    have a := ih h.pair (orbit_pos hx 2)
    have b : width (orbit x 2) + 1 = width (U x) :=
      width_even (positive hx) h.even_next
    have := width_step hx
    omega

theorem width_cap (hx : 0 < x) (t : Nat) : width (orbit x t) ≤ 2 * width x := by
  let k := width x - 1
  have hw : width x = k+1 := by have := width_pos.mpr hx; unfold k; omega
  by_cases before : t < k
  · have := growth_bound hx t; omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before)
  rw [orbit_add]
  have h := (arrival hw).1.width_pairs (orbit_pos hx k) (u/2)
  have g := growth_bound hx k
  rcases Nat.mod_two_eq_zero_or_one u with e|e
  · rw [show u = 2*(u/2) by omega]; omega
  · rw [show u = 2*(u/2)+1 by omega,orbit]
    have := width_step (orbit_pos (orbit_pos hx k) (2*(u/2)))
    omega

theorem no_escape (hx : 0 < x) :
    ¬ (∀ b : Nat, ∃ t, ∀ s, t ≤ s → b < width (orbit x s)) := by
  intro h
  obtain ⟨t,higher⟩ := h (2 * width x)
  exact Nat.not_lt.mpr (width_cap hx t) (higher t (Nat.le_refl _))

theorem stays_in_cycle (j : Nat) : orbit 1 j = 1 ∨ orbit 1 j = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [orbit]
    rcases ih with e|e
    · exact Or.inr (by rw [e,trivial_cycle.1])
    · exact Or.inl (by rw [e,trivial_cycle.2])

theorem only_cycle (hx : 0 < x) :
    (∃ k, 0 < k ∧ orbit x k = x) ↔ x = 1 ∨ x = 2 := by
  constructor
  · rintro ⟨k,hk,loop⟩
    obtain ⟨t,hit⟩ := convergence x hx
    have repeats (j : Nat) : orbit x (j*k) = x := by
      induction j with
      | zero => simp [orbit]
      | succ j ih => rw [Nat.succ_mul,orbit_add,ih,loop]
    obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right t hk)
    have e := repeats t
    rw [h,orbit_add,hit] at e
    exact e ▸ stays_in_cycle j
  · rintro (rfl|rfl) <;> exact ⟨2,by decide,by decide +kernel⟩

open SmallMachineFiveArithmetic in
/-- End-to-end statement using the same rule and ordinary iteration as
the original five-state characterization. -/
theorem alternative (x : Nat) (hx : 0 < x) :
    (∃ t, t + 1 ≤ width x * (width x + 2) ∧ Nat.repeat (rule true) t x = 1) ∧
    (∀ t, width (Nat.repeat (rule true) t x) ≤ 2 * width x) := by
  have eq (k : Nat) : Nat.repeat (rule true) k x = orbit x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.repeat,ih]; rfl
  simp only [eq]
  exact ⟨bounded_time hx,width_cap hx⟩

end SmallMachineU
