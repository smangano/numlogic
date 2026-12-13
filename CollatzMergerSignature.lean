import CollatzRunDescent

/-!
# Balanced meetings for two orbits that reach 1

A balanced meeting compares the shortcut endpoint and the number of odd
departures at the same time. The return 1 → 2 → 1 takes two shortcuts and
one odd departure. Thus twice the odd count minus time at a visit to 1 is
independent of the chosen visit.
-/

namespace CollatzMergerSignature

open CollatzDescent CollatzRunDescent

def BalancedMeeting (x y : Nat) : Prop :=
  ∃ h, iterate x h = iterate y h ∧ oddCount x h = oddCount y h

private theorem cycle_clock (h : Nat) :
    iterate 1 h = 1 + h % 2 ∧ 2 * oddCount 1 h = h + h % 2 := by
  match h with
  | 0 => decide
  | 1 => decide
  | h + 2 =>
    have prev := cycle_clock h
    rw [Nat.add_comm h 2, iterate_add_steps, oddCount_add_steps]
    rw [show iterate 1 2 = 1 by decide, show oddCount 1 2 = 1 by decide]
    omega

private theorem after_hit (x t h : Nat) (hit : iterate x t = 1) (later : t ≤ h) :
    iterate x h = 1 + (h-t) % 2 ∧
      2 * oddCount x h + t = 2 * oddCount x t + h + (h-t) % 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, h = t + k := ⟨h-t, by omega⟩
  rw [iterate_add_steps, oddCount_add_steps, hit]
  have := cycle_clock k
  omega

/-- Moving the time terms to opposite sides expresses equality of the two signed integers
`2 * oddCount - time` without truncated subtraction in the naturals.
The supplied visits to 1 can be any visits. -/
theorem balanced_iff_signature {x y tx ty : Nat}
    (hx : iterate x tx = 1) (hy : iterate y ty = 1) :
    BalancedMeeting x y ↔ 2 * oddCount x tx + ty = 2 * oddCount y ty + tx := by
  constructor
  · rintro ⟨t, states, counts⟩
    let h := t + (tx + ty)
    have joined : iterate x h = iterate y h := by
      simp only [h, iterate_add_steps x t, iterate_add_steps y t, states]
    have same : oddCount x h = oddCount y h := by
      simp only [h, oddCount_add_steps x t, oddCount_add_steps y t, counts, states]
    have ex := after_hit x tx h hx (by dsimp [h]; omega)
    have ey := after_hit y ty h hy (by dsimp [h]; omega)
    omega
  · intro sig
    let h := tx + ty
    refine ⟨h, ?_⟩
    have ex := after_hit x tx h hx (by dsimp [h]; omega)
    have ey := after_hit y ty h hy (by dsimp [h]; omega)
    omega

/-- Candidates must be strictly smaller than the original seed. Their
balanced counters start after the forced ten shortcuts of each trajectory. -/
def MissesSmaller (seed b : Nat) : Prop :=
  ∀ j : Nat, 1024 * (b+j) - 1 < seed →
    ¬ BalancedMeeting (iterate seed 10) (iterate (1024 * (b+j)-1) 10)

private def guardTime : Nat → Nat
  | 1 => 32
  | 2 => 90
  | 3 => 89
  | 4 => 91
  | 5 => 66
  | 6 => 90
  | _ => 0

private theorem misses_of_table (seed b size tx : Nat)
    (covers : ∀ j, 1024 * (b+j) - 1 < seed → j < size)
    (hit : iterate (iterate seed 10) tx = 1)
    (table : ∀ j : Fin size,
      let y := iterate (1024 * (b+j.val)-1) 10
      let ty := guardTime (b+j.val)
      iterate y ty = 1 ∧
        2 * oddCount (iterate seed 10) tx + ty ≠ 2 * oddCount y ty + tx) :
    MissesSmaller seed b := by
  intro j smaller meet
  obtain ⟨hy, ne⟩ := table ⟨j, covers j smaller⟩
  exact ne ((balanced_iff_signature hit hy).mp meet)

set_option maxRecDepth 8192 in
/-- Three convergent permanent misses. The last two seeds differ by the
modulus 1024 of the original exact-nine progression. -/
theorem convergent_permanent_misses :
    (iterate 3583 66 = 1 ∧ MissesSmaller 3583 1) ∧
    (iterate 5631 103 = 1 ∧ MissesSmaller 5631 1) ∧
    (iterate 6655 108 = 1 ∧ MissesSmaller 6655 2) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · exact misses_of_table 3583 1 3 56 (by intro j h; omega) (by decide) (by decide)
  · exact misses_of_table 5631 1 5 93 (by intro j h; omega) (by decide) (by decide)
  · exact misses_of_table 6655 2 5 98 (by intro j h; omega) (by decide) (by decide)

/-- Any one residue class containing every permanent miss in this family
has modulus dividing 1024, which already divides all differences in the row. -/
theorem common_modulus_dvd_1024 (m a : Nat)
    (common : ∀ (b : Nat) (r : Fin 3), 0 < b →
      let n := 1024 * (3*b + r.val) + 511
      MissesSmaller n b → n % m = a) : m ∣ 1024 := by
  have first : 5631 % m = a :=
    common 1 2 (by decide) convergent_permanent_misses.2.1.2
  have second : 6655 % m = a :=
    common 2 0 (by decide) convergent_permanent_misses.2.2.2
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (second.trans first.symm))

set_option maxRecDepth 8192 in
/-- Dropping the smaller-seed requirement admits a witness for 3583. -/
theorem meets_larger_companion :
    BalancedMeeting (iterate 3583 10) (iterate 5119 10) := ⟨66, by decide⟩

/-- Global minimality is among all positive integers, independently of the companion list. -/
structure LeastNonconverger (n : Nat) : Prop where
  positive : 0 < n
  avoids_one : ∀ t, iterate n t ≠ 1
  smaller : ∀ m, 0 < m → m < n → ∃ t, iterate m t = 1

private theorem no_smaller_iterate {n t : Nat} (h : LeastNonconverger n)
    (pos : 0 < iterate n t) : ¬ iterate n t < n := by
  intro lt
  obtain ⟨k, hit⟩ := h.smaller _ pos lt
  exact h.avoids_one (t+k) ((iterate_add_steps n t k).trans hit)

/-- Even seeds halve immediately. A seed `4q+1` reaches `3q+1` in two shortcuts. -/
theorem least_mod_four {n : Nat} (h : LeastNonconverger n) : n % 4 = 3 := by
  have pos := h.positive
  have ne : n ≠ 1 := h.avoids_one 0
  by_cases even : n % 2 = 0
  · have e : iterate n 1 = n/2 := by simp [iterate, step, even]
    have no := no_smaller_iterate (t := 1) h (by rw [e]; omega)
    rw [e] at no
    omega
  · by_cases one : n % 4 = 1
    · have e : iterate n 2 = 1 + 3*(n/4) := by
        have form : n = 1 + 2^2*(n/4) := by omega
        conv => lhs; rw [form, iterate_add_pow_mul]
        rfl
      have no := no_smaller_iterate (t := 2) h (by rw [e]; omega)
      rw [e] at no
      omega
    · omega

/-- If `n = 3q+2`, then the smaller odd predecessor `2q+1` maps to `n`. -/
theorem least_not_two_mod_three {n : Nat} (h : LeastNonconverger n) : n % 3 ≠ 2 := by
  intro two
  have four := least_mod_four h
  let m := 2*(n/3)+1
  have source : step m = n := by
    have odd : ¬ m % 2 = 0 := by dsimp [m]; omega
    rw [step, if_neg odd]
    dsimp [m]
    omega
  obtain ⟨t, hit⟩ := h.smaller m (by dsimp [m]; omega) (by dsimp [m]; omega)
  cases t with
  | zero => change m = 1 at hit; dsimp [m] at hit; omega
  | succ k => rw [iterate_succ, source] at hit; exact h.avoids_one k hit

/-- The middle remainder of the exact-nine family cannot be the globally least counterexample. -/
theorem least_exact_nine_row {b : Nat} {r : Fin 3}
    (h : LeastNonconverger (1024*(3*b+r.val)+511)) : r.val ≠ 1 := by
  have three := least_not_two_mod_three h
  omega

end CollatzMergerSignature
