import SmallMachine13814Window

/-!
# First synchronization on 13814

Claude's 17 exceptional windows can hide a nonzero high part, but only
until its lowest one reaches the window. This gives a uniform deadline
for the first permanent five-bit block. It says nothing about how many
further blocks are added before cycle entry.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow
open SmallMachinePump (run_add)
open SmallMachineRegular (width)

private theorem evenC (v : Nat) : scan 13814 2 (2*v) = 2 * scan 13814 2 v := by
  have e := scan_split 1 2 0 v (by decide)
  simpa only [Nat.pow_one, Nat.zero_add, scan_zero, show flush 13814 2 = 0 by decide,
    Nat.zero_mod, show after 1 2 0 = 2 by decide] using e

/-- C preserves every initial zero and the first one. Equivalently
it preserves divisibility by each power of two, including on zero. -/
theorem zerosC (k u : Nat) : 2^k ∣ scan 13814 2 u ↔ 2^k ∣ u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ']
    by_cases h : 2 ∣ u
    · obtain ⟨v,rfl⟩ := h
      rw [evenC, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2), ih]
    · have no : ¬ 2 ∣ scan 13814 2 u := by have := parityC u; omega
      exact iff_of_false (fun e => no (Nat.dvd_trans (Nat.dvd_mul_right 2 (2^k)) e))
        (fun e => h (Nat.dvd_trans (Nat.dvd_mul_right 2 (2^k)) e))

/-- A one among the next j bits above a surviving window guarantees a
hit in at most j+8 ticks. The high part need not shrink in magnitude. -/
theorem above_exception (j r u : Nat) (hr : r ∈ exceptions) (bit : ¬ 2^j ∣ u) :
    ∃ t ≤ j+8, Locked (run 13814 (r + 512*u) t) := by
  induction j generalizing r u with
  | zero => simp at bit
  | succ j ih =>
    suffices ∃ t ≤ j+8, Locked (run 13814 (tick 13814 (r + 512*u)) t) by
      obtain ⟨t,ht,hit⟩ := this
      exact ⟨1+t,by omega,by rw [run_add]; exact hit⟩
    by_cases h : 2 ∣ u
    · obtain ⟨v,rfl⟩ := h
      rw [Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at bit
      rw [lift_exception hr, evenC, ← Nat.mul_assoc]
      exact ih _ _ (small_exception hr).2.1 (by rwa [zerosC])
    · obtain ⟨t,ht,hit⟩ := odd_exit (u := u) hr (by omega)
      exact ⟨t,by omega,hit⟩

private theorem fits (x : Nat) : x < 2^width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; exact Nat.two_pow_pos _
    have := ih (x/2) (by omega)
    rw [width, if_neg hx, Nat.pow_succ]
    omega

/-- Every input outside the explicit list locks by max(13,n−1).
The deadline uses the width of the original input. -/
theorem first_lock (x : Nat) (hx : x ∉ exceptions) :
    ∃ t ≤ max 13 (width x - 1), Locked (run 13814 x t) := by
  rcases window x with hr|⟨t,h,hit⟩
  · have pos : 0 < x/512 := by
      apply Classical.byContradiction; intro h
      have : x%512 = x := by omega
      exact hx (this ▸ hr)
    have w : 9 ≤ width x := by
      apply Classical.byContradiction; intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show width x ≤ 9 by omega)
      have fit := fits x
      omega
    have nd : ¬ 2^(width x - 9) ∣ x/512 := by
      intro d
      have le := Nat.le_of_dvd pos d
      have fit := fits x
      rw [show width x = 9 + (width x - 9) by omega, Nat.pow_add] at fit
      change x < 512 * 2^(width x - 9) at fit
      omega
    obtain ⟨t,ht,hit⟩ := above_exception _ _ _ hr nd
    rw [Nat.mod_add_div] at hit
    exact ⟨t,by omega,hit⟩
  · exact ⟨t,by omega,hit⟩

/-- In these six residues, bit five cannot disturb the five-bit output.
The low block advances in the prescribed order. -/
theorem lock_phase {x : Nat} (h : Locked x) :
    Locked (tick 13814 x) ∧ (x%32, tick 13814 x%32) ∈
      [(29,10),(10,23),(23,9),(9,20),(20,27),(27,29)] := by
  have check : ∀ r : Fin 64, r.val % 32 ∈ base →
      tick 13814 r.val % 32 ∈ base ∧ (r.val%32, tick 13814 r.val%32) ∈
        [(29,10),(10,23),(23,9),(9,20),(20,27),(27,29)] := by
    decide +kernel
  have e : tick 13814 x % 32 = tick 13814 (x%64) % 32 :=
    run_low 5 1 x _ (by change x%64 = x%64%64; omega)
  unfold Locked at *
  rw [e]
  have c := check ⟨x%64,by omega⟩
  simp only [show x%64%32 = x%32 by omega] at c
  exact c h

theorem lock_forever {x : Nat} (h : Locked x) (t : Nat) : Locked (run 13814 x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact (lock_phase ih).1

/-- The complete exceptional basin. All 17 enter the two-cycle by tick five. -/
theorem exceptional_iff (x : Nat) :
    x ∈ exceptions ↔ ∀ t, ¬ Locked (run 13814 x t) := by
  constructor
  · intro h t
    have keep : run 13814 x t ∈ exceptions := by
      induction t with
      | zero => exact h
      | succ t ih => exact (small_exception ih).2.1
    exact (small_exception keep).2.2.1
  · intro h
    apply Classical.byContradiction; intro ne
    obtain ⟨t,_,hit⟩ := first_lock x ne
    exact h t hit

/-- The same list is precisely the basin of the two-cycle. -/
theorem two_cycle_iff (x : Nat) :
    (∃ t, run 13814 x t ≤ 1) ↔ x ∈ exceptions := by
  constructor
  · rintro ⟨t,ht⟩
    have e : run 13814 x t ∈ exceptions := by
      rcases (show run 13814 x t = 0 ∨ run 13814 x t = 1 by omega) with a|a <;>
        rw [a] <;> decide
    apply (exceptional_iff x).mpr
    intro s hit
    have later := lock_forever hit t
    rw [← run_add, Nat.add_comm, run_add] at later
    exact (exceptional_iff _).mp e s later
  · exact fun e => ⟨5,(small_exception e).2.2.2⟩

/-- At the strengthened deadline or any later time the low end has
settled. Either the whole number is 0 or 1, or a base block is present. -/
theorem synchronization_bound (x t : Nat) (h : max 13 (width x - 1) ≤ t) :
    run 13814 x t ≤ 1 ∨ Locked (run 13814 x t) := by
  by_cases e : x ∈ exceptions
  · have le := (small_exception e).2.2.2
    have stay (z k : Nat) (hz : z ≤ 1) : run 13814 z k ≤ 1 := by
      induction k with
      | zero => exact hz
      | succ k ih =>
        rw [run]
        rcases (show run 13814 z k = 0 ∨ run 13814 z k = 1 by omega) with a|a <;>
          rw [a] <;> decide +kernel
    left
    rw [show t = 5 + (t-5) by omega, run_add]
    exact stay _ _ le
  · obtain ⟨j,hj,hit⟩ := first_lock x e
    right
    rw [show t = j + (t-j) by omega, run_add]
    exact lock_forever hit _

/-- The originally proposed deadline follows as a corollary. -/
theorem first_synchronization (x t : Nat) (h : max 13 (width x + 1) ≤ t) :
    run 13814 x t ≤ 1 ∨ Locked (run 13814 x t) :=
  synchronization_bound x t (by omega)

end SmallMachine13814.Sync
