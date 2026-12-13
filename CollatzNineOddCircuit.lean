import CollatzRunDescent

/-!
# Consecutive exact returns through nine odd shortcuts and one halving

The starts of this ten-step circuit are precisely 511 modulo 1024. On each
completed circuit the positive quantity `18659*n + 19171` loses ten factors
of two. Thus each positive orbit must eventually depart from this particular
repeating circuit, although a positive seed can realize any finite number of
copies. A departure can still lead to a different return to 511 modulo 512.
-/

namespace CollatzNineOddCircuit

open CollatzDescent CollatzRunDescent

/-- The fixed parity word, read in chronological order. -/
def circuitBit (t : Nat) : Nat := if t % 10 < 9 then 1 else 0

/-- Copies on one actual orbit, with the clock reset after each ten steps. -/
def Copies (n : Nat) : Nat → Prop
  | 0 => True
  | r + 1 => n % 1024 = 511 ∧ Copies (iterate n 10) r

def displacement (n : Nat) : Nat := 18659 * n + 19171

private theorem reference : ∀ t : Fin 10, iterate 511 t % 2 = circuitBit t := by decide

/-- The residue condition means exactly nine successive odd inputs followed
by one even input. The larger class 511 modulo 512 allows either tenth bit. -/
theorem circuit_iff (n : Nat) :
    n % 1024 = 511 ↔ ∀ t < 10, iterate n t % 2 = circuitBit t := by
  constructor
  · intro residue t ht
    have repr := Nat.mod_add_div n 1024
    rw [residue] at repr
    have same := prefix_parity_preserved 511 (n / 1024) 10 t ht
    change iterate (511 + 1024 * (n / 1024)) t % 2 = _ at same
    rw [repr] at same
    exact same.trans (reference ⟨t, ht⟩)
  · intro h
    exact parity_prefix_injective n 511 10
      (fun t ht => (h t ht).trans (reference ⟨t, ht⟩).symm)

/-- Exact affine action on the ten-step orbit. -/
theorem circuit_step (n : Nat) (hr : n % 1024 = 511) :
    1024 * iterate n 10 = 19683 * n + 19171 := by
  have repr := Nat.mod_add_div n 1024
  rw [hr] at repr
  have lift := iterate_add_pow_mul 511 (n / 1024) 10
  change iterate (511 + 1024 * (n / 1024)) 10 = 9841 + 19683 * (n / 1024) at lift
  rw [repr] at lift
  omega

/-- The odd multiplier does not replace any factor of two removed here. -/
theorem displacement_step (n : Nat) (hr : n % 1024 = 511) :
    1024 * displacement (iterate n 10) = 19683 * displacement n := by
  have step := circuit_step n hr
  unfold displacement
  omega

private theorem divisible_iff_residue (n : Nat) :
    1024 ∣ displacement n ↔ n % 1024 = 511 := by
  constructor
  · rintro ⟨q, eq⟩
    unfold displacement at eq
    have undo : 1024 ∣ n+513 := by
      exact ⟨203*q-(3699*n+3800), by omega⟩
    omega
  · intro residue
    have repr := Nat.mod_add_div n 1024
    rw [residue] at repr
    unfold displacement
    exact ⟨9330+18659*(n/1024), by omega⟩

private theorem next_power (n r : Nat) (hr : n % 1024 = 511) :
    1024^(r+1) ∣ displacement n ↔ 1024^r ∣ displacement (iterate n 10) := by
  have shift := displacement_step n hr
  have cop := (by decide : Nat.Coprime 1024 19683).pow_left (r+1)
  constructor
  · intro d
    have mul := Nat.dvd_mul_left_of_dvd d 19683
    rw [← shift, Nat.pow_succ'] at mul
    exact (Nat.mul_dvd_mul_iff_left (by decide)).mp mul
  · intro d
    apply cop.dvd_of_dvd_mul_left
    rw [← shift, Nat.pow_succ']
    exact (Nat.mul_dvd_mul_iff_left (by decide)).mpr d

/-- A finite countdown on the starting integer, exact in both directions. -/
theorem copies_iff (n r : Nat) : Copies n r ↔ 1024^r ∣ displacement n := by
  induction r generalizing n with
  | zero => simp [Copies]
  | succ r ih =>
    constructor
    · rintro ⟨hr, copies⟩
      exact (next_power n r hr).mpr ((ih _).mp copies)
    · intro d
      have one := Nat.dvd_trans (Nat.pow_dvd_pow 1024 (show 1 ≤ r+1 by omega)) d
      rw [Nat.pow_one] at one
      have hr := (divisible_iff_residue n).mp one
      exact ⟨hr, (ih _).mpr ((next_power n r hr).mp d)⟩

/-- A width-sized upper bound on consecutive copies starting at a fixed seed. -/
theorem clock_bound (n r : Nat) (h : Copies n r) : 10*r ≤ (displacement n).log2 := by
  have pos : 0 < displacement n := by unfold displacement; omega
  apply (Nat.le_log2 (Nat.ne_of_gt pos)).mpr
  rw [Nat.pow_mul]
  exact Nat.le_of_dvd pos ((copies_iff n r).mp h)

theorem fixed_seed_exits (n : Nat) : ∃ r, ¬ Copies n r := by
  refine ⟨(displacement n).log2 + 1, fun h => ?_⟩
  have := clock_bound _ _ h
  omega

private theorem copies_from_parities (n r : Nat)
    (h : ∀ t < 10*r, iterate n t % 2 = circuitBit t) : Copies n r := by
  induction r generalizing n with
  | zero => trivial
  | succ r ih =>
    refine ⟨(circuit_iff n).mpr (fun t ht => h t (by omega)), ih _ ?_⟩
    intro t ht
    have tail := h (10+t) (by omega)
    rw [iterate_add_steps] at tail
    simpa [circuitBit, Nat.add_mod] using tail

/-- No uniform finite exit clock can work for all positive starts in the class. -/
theorem arbitrarily_long (r lower : Nat) :
    ∃ n, lower < n ∧ n % 512 = 511 ∧ Copies n r := by
  let width := 10*(r+1)
  have bits (t : Nat) : circuitBit t < 2 := by unfold circuitBit; split <;> decide
  obtain ⟨a, _, realized⟩ := parity_prefix_realized circuitBit bits width
  let n := a + 2^width*(lower+1)
  have bigger : lower < n := by
    have hpow := Nat.two_pow_pos width
    have grow := Nat.mul_le_mul_right (lower+1) (show 1 ≤ 2^width by omega)
    dsimp [n]
    omega
  have actual (t : Nat) (ht : t < width) : iterate n t % 2 = circuitBit t :=
    (prefix_parity_preserved a (lower+1) width t ht).trans (realized t ht)
  have ten := (circuit_iff n).mpr (fun t ht => actual t (by dsimp [width]; omega))
  refine ⟨n, bigger, ?_, copies_from_parities n r (fun t ht => actual t (by dsimp [width]; omega))⟩
  omega

end CollatzNineOddCircuit
