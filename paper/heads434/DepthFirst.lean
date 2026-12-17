import DepthBounds

/-!
# The seeds missed at the first uncovered depth

Let L be the least common multiple of the integers through M. At
depth L a distinct pair can escape the family only if it gains or
loses exactly L binary digits. Three ticks gain at most two digits,
so for L ≥ 3 the only possibility is a run of L halvings.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open CollatzDescent

/-- Three ticks multiply x+1 by at most 27/8, strictly less than four.
The remaining ticks can each add at most one binary digit. -/
theorem width_gain_lt {x t : ℕ} (hx : 0 < x) (ht : 3 ≤ t) :
    width (iterate x t) < width x + t := by
  have one (n : ℕ) : 2 * (step n + 1) ≤ 3 * (n+1) := by
    unfold step
    split <;> omega
  have three : step (step (step x)) ≤ x*2^2 + 3 := by
    have := one x
    have := one (step x)
    have := one (step (step x))
    omega
  have size := width_mono three
  rw [width_plus hx (by decide : 3 < 2^2)] at size
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 3 k]
  change width (iterate (step (step (step x))) k) < width x + (k+3)
  have := (width_gap (step (step (step x))) k).1
  omega

/-- The width drops at every tick exactly when the low t bits are zero. -/
theorem width_full_drop {x : ℕ} (hx : 0 < x) (t : ℕ) :
    width x = width (iterate x t) + t ↔ 2^t ∣ x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ, pow_succ']
    by_cases even : 2 ∣ x
    · obtain ⟨z,rfl⟩ := even
      have next : step (2*z) = z := by simp [step]
      have size : width (2*z) = width z + 1 := by
        rw [width, ite_eq_right (by omega)]
        simp
      rw [next, size, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
        ← ih (x := z) (by omega)]
      omega
    · have le := width_mono (show x ≤ step x by
        rw [step, ite_eq_right (mt Nat.dvd_of_mod_eq_zero even)]
        omega)
      have gap := (width_gap (step x) t).2
      exact iff_of_false (by omega) (fun h => even (dvd_trans (dvd_mul_right _ _) h))

/-- Among distinct pairs at the first uncovered depth, the missed
seeds are precisely the positive multiples of 2 raised to that depth. -/
theorem family_first_miss {M x : ℕ} (hL : 3 ≤ Nat.lcmUpto M) (hx : 0 < x)
    (ne : x ≠ iterate x (Nat.lcmUpto M)) :
    (¬ ∃ R ∈ family M, R.cmp x (iterate x (Nat.lcmUpto M))) ↔
      2 ^ Nat.lcmUpto M ∣ x := by
  rw [family_iff, ← width_full_drop hx]
  have gain := width_gain_lt hx hL
  have drop := (width_gap x (Nat.lcmUpto M)).2
  set L := Nat.lcmUpto M
  set y := iterate x L
  constructor
  · intro miss
    have diff : width x ≠ width y := fun h => miss (.inl ⟨h,ne⟩)
    have same (d : ℕ) (hd : d ∈ powers M) : width x % d = width y % d :=
      by_contra fun bad => miss (.inr ⟨d,hd,bad⟩)
    have far {a b : ℕ} (lt : a < b) (eq : ∀ d ∈ powers M, a % d = b % d) :
        a + L ≤ b := by
      have dvd : L ∣ b-a :=
        powers_dvd M _ (fun d hd => (Nat.modEq_iff_dvd' lt.le).mp (eq d hd))
      have := Nat.le_of_dvd (show 0 < b-a by omega) dvd
      omega
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact (gain.not_ge (far lt same)).elim
    · exact Nat.le_antisymm drop (far gt (fun d hd => (same d hd).symm))
  · rintro size (⟨eq,_⟩ | ⟨d,hd,diff⟩)
    · omega
    have dvd : d ∣ L := divides_lcm (powers_mem M d hd).1 (powers_mem M d hd).2
    exact diff (by rw [size, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod])

/-- Without the distinctness requirement, a return to the seed is
also missed because all the comparisons are strict. -/
theorem family_first_miss_or_return {M x : ℕ} (hL : 3 ≤ Nat.lcmUpto M) (hx : 0 < x) :
    (¬ ∃ R ∈ family M, R.cmp x (iterate x (Nat.lcmUpto M))) ↔
      x = iterate x (Nat.lcmUpto M) ∨ 2 ^ Nat.lcmUpto M ∣ x := by
  by_cases eq : x = iterate x (Nat.lcmUpto M)
  · simp [family_iff, ← eq]
  · rw [family_first_miss hL hx eq, or_iff_right eq]

end SmallMachineRank.Depth
