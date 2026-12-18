import SmallMachineUConvergence

/-!
# A finite agreement test for shortcut Collatz

After the first n-1 steps of U on an n-bit input, alternate wires are
zero. At the first subsequent odd input, agreement with shortcut Collatz
forces the common image to be a power of two. The remaining steps halve.
-/

namespace SmallMachineU
open SmallMachineRegular SmallMachineFiveArithmetic

variable {x : Nat}

/-- The largest sparse word of a given positive width has alternating
ones and zeros, starting and ending in one. -/
theorem Sparse.triple_bound (h : Sparse x) (hx : 0 < x) :
    3*x + 1 ≤ 2^(width x + 1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have bit := h 0
    change x.testBit 1 = false at bit
    rw [Nat.testBit_succ, Nat.testBit_zero, decide_eq_false_iff_not] at bit
    by_cases small : x < 4
    · have : x = 1 := by omega
      subst x
      decide +kernel
    have lower : Sparse (x/2/2) := by
      intro i
      rw [Nat.testBit_div_two,Nat.testBit_div_two,show 2*i+1+1+1 = 2*(i+1)+1 by omega]
      exact h (i+1)
    have bound := ih (x/2/2) (by omega) lower (by omega)
    rw [width.eq_1 x, if_neg (by omega), width.eq_1 (x/2), if_neg (by omega),
      Nat.pow_succ, Nat.pow_succ 2 (width (x/2/2)+1)]
    omega

theorem Sparse.common_power (h : Sparse x) (ho : x%2 = 1)
    (same : rule false x = U x) : U x = 2^width x := by
  have topBit := (top _ _ (width_odd ho)).1
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at topBit
  have ge : 2^width x ≤ U x := by
    by_cases lt : U x < 2^width x
    · rw [Nat.div_eq_of_lt lt] at topBit
      contradiction
    omega
  have bound := h.triple_bound (by omega)
  rw [Nat.pow_succ] at bound
  have step := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega, same] at step
  omega

private theorem halve_power (n : Nat) : orbit (2^n) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ', Nat.add_comm n 1, orbit_add]
    change orbit (rule true (2*2^n)) n = 1
    rw [even,ih]

private theorem sparse_hit (h : Sparse x) (hx : 0 < x)
    (same : ∀ i, i < width x → rule false (orbit x i) = U (orbit x i)) :
    orbit x (width x + 1) = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · have drop : width (orbit x 2) + 2 = width x := by
        change width (U (U x)) + 2 = _
        have := width_even (positive hx) h.even_next
        have := width_even hx he
        omega
      have lt : orbit x 2 < x := by
        change U (U x) < x
        rw [even_U h.even_next, even_U he]
        omega
      rw [show width x + 1 = 2+(width (orbit x 2)+1) by omega, orbit_add]
      apply ih _ lt h.pair (orbit_pos hx 2)
      intro i hi
      rw [← orbit_add]
      exact same _ (by omega)
    · rw [Nat.add_comm (width x), orbit_add]
      change orbit (U x) (width x) = 1
      rw [h.common_power ho (same 0 (width_pos.mpr hx)), halve_power]

theorem agreement_hit (hx : 0 < x)
    (same : ∀ i, i ≤ 3 * width x → Nat.repeat (rule false) i x = orbit x i) :
    ∃ t, t < 3 * width x ∧ Nat.repeat (rule false) t x = 1 := by
  let k := width x - 1
  have hw : width x = k+1 := by have := width_pos.mpr hx; unfold k; omega
  have bound := growth_bound hx k
  refine ⟨k+(width (orbit x k)+1),by omega,?_⟩
  rw [same _ (by omega),orbit_add]
  apply sparse_hit (arrival hw).1 (orbit_pos hx k)
  intro i hi
  have step := same (k+i+1) (by omega)
  rw [Nat.repeat,same (k+i) (by omega),orbit,orbit_add] at step
  exact step

private theorem repeat_add (x s t : Nat) :
    Nat.repeat (rule false) (s+t) x =
      Nat.repeat (rule false) t (Nat.repeat (rule false) s x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,Nat.repeat,ih,Nat.repeat]

/-- If a positive shortcut orbit never reaches 1, every restart must
encounter a step where the two local rules give different answers. -/
theorem restart_disagreement (hx : 0 < x)
    (never : ∀ t, Nat.repeat (rule false) t x ≠ 1) (s : Nat) :
    ∃ i, i < 3 * width (Nat.repeat (rule false) s x) ∧
      rule false (Nat.repeat (rule false) (s+i) x) ≠ U (Nat.repeat (rule false) (s+i) x) := by
  have pos (j : Nat) : 0 < Nat.repeat (rule false) j x := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Nat.repeat,rule]
      split
      · omega
      · unfold value
        change 0 < 3*_ + 2 + _
        omega
  apply Classical.byContradiction
  intro no
  let y := Nat.repeat (rule false) s x
  have agree (i : Nat) (hi : i ≤ 3 * width y) :
      Nat.repeat (rule false) i y = orbit y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have eq : rule false (Nat.repeat (rule false) (s+i) x) =
          U (Nat.repeat (rule false) (s+i) x) :=
        Classical.byContradiction fun ne => no ⟨i,Nat.lt_of_succ_le hi,ne⟩
      rw [repeat_add] at eq
      rw [Nat.repeat,orbit,← ih (by omega)]
      exact eq
  obtain ⟨t,_,hit⟩ := agreement_hit (pos s) agree
  exact never (s+t) (by rw [repeat_add]; exact hit)

theorem nine_contrast :
    Nat.repeat (rule false) 3 9 = 11 ∧ orbit 9 3 = 17 := by decide +kernel

end SmallMachineU
