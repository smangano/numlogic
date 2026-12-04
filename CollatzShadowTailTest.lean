import CollatzParityWords
import CollatzMersenneHardLift

/-!
# The normalized family at gap zero and residual valuation zero

The pair is (729*u-1, 729*u-10) for positive odd u. Its full normalized
domain includes tails beyond those realized by the hard Mersenne exponents.
-/

namespace CollatzShadowTailTest

open CollatzDescent CollatzRunDescent CollatzCoalescence

set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

/-- The first normalized tail prevents an equal-clock merger theorem
on the full family. -/
theorem first_tail_opposite_phases : ∀ t, iterate 728 t ≠ iterate 719 t :=
  CollatzParityWords.never_equal_clock_of_opposite_phases 728 719 62
    (by decide) (by decide)

/-- At unequal clocks the first normalized tail does have a merger. -/
theorem first_tail_unequal_clock_join : iterate 728 27 = 719 := by decide

/-- The hard Mersenne member M=3 has opposite terminal phase to both of
its preceding Mersenne starts at synchronized post-crest clocks. -/
theorem actual_mersenne_opposite_phases : ∀ t,
    iterate (3^55-1) t ≠ iterate (3^54-1) t ∧
    iterate (3^55-1) t ≠ iterate (3^53-1) t := by
  intro t
  exact ⟨CollatzParityWords.never_equal_clock_of_opposite_phases
    (3^55-1) (3^54-1) 489 (by decide) (by decide) t,
    CollatzParityWords.never_equal_clock_of_opposite_phases
    (3^55-1) (3^53-1) 489 (by decide) (by decide) t⟩

private def mask : List Nat → Nat
  | [] => 0
  | a::as => 2^a ||| mask as

private theorem testBit_mask (values : List Nat) (a : Nat) :
    (mask values).testBit a = true ↔ a ∈ values := by
  induction values with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Powers of two visit every unit modulo 2187 starting from 2158. -/
private theorem covers_units :
    mask ((List.range 1458).map (fun j => (2158*2^j)%2187)) =
    mask ((List.range 2187).filter (fun a => a%3 != 0)) := by decide +kernel

private theorem exponent_for_residue (n : Nat) (unit : n%3 ≠ 0) :
    ∃ t, 0<t ∧ (2^t*n)%2187=2158 := by
  have residueUnit : (n%2187)%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 2187)]
    exact unit
  have listed : n%2187 ∈ (List.range 2187).filter (fun a => a%3 != 0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), by simpa⟩
  have bit := (testBit_mask _ _).mpr listed
  rw [← covers_units] at bit
  obtain ⟨j, index, residue⟩ := List.mem_map.mp ((testBit_mask _ _).mp bit)
  have small := List.mem_range.mp index
  let t := 1458-j
  have full : t+j=1458 := by dsimp [t]; omega
  have power : 2^t*(2158*2^j) = 2158*(2^1458) := by
    calc
      _ = 2158*(2^t*2^j) := by ac_rfl
      _ = _ := by rw [← Nat.pow_add, full]
  refine ⟨t, by dsimp [t]; omega, ?_⟩
  rw [← Nat.mul_mod_mod (2^t) n 2187, ← residue, Nat.mul_mod_mod, power]

/-- Every positive integer prime to three has an ancestor on the odd
side of the normalized family. -/
theorem normalized_tail_ancestor (n : Nat) (unit : n%3 ≠ 0) :
    ∃ u, u%2 = 1 ∧ ∃ t, iterate (729*u-10) t = n := by
  obtain ⟨t, positive, residue⟩ := exponent_for_residue n unit
  let q := (2^t*n)/2187
  have form : 2^t*n=2158+2187*q :=
    (residue ▸ Nat.mod_add_div (2^t*n) 2187).symm
  obtain ⟨r, rfl⟩ : ∃ r, t=r+1 := ⟨t-1, by omega⟩
  rw [Nat.pow_succ, show 2^r*2*n=2*(2^r*n) by ac_rfl] at form
  have source : 729*(q+1)-10=719+729*q := by omega
  have odd : (719+729*q)%2=1 := by omega
  refine ⟨q+1, by omega, r+1, ?_⟩
  have next : step (719+729*q)=2^r*n := by
    rw [step, if_neg (by omega : (719+729*q)%2≠0)]
    omega
  rw [source, show r+1=1+r by omega, iterate_add_steps, show
    iterate (719+729*q) 1 = step (719+729*q) by rfl, next, iterate_two_pow_mul]

private theorem reaches_unit (n : Nat) (positive : 0<n) :
    ∃ t, 0<iterate n t ∧ iterate n t%3≠0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2=0
    · have small : n/2<n := by omega
      have nextPos : 0<n/2 := by omega
      obtain ⟨t, pos, unit⟩ := ih (n/2) small nextPos
      refine ⟨t+1, ?_⟩
      rw [iterate_succ, step, if_pos even]
      exact ⟨pos, unit⟩
    · refine ⟨1, ?_⟩
      rw [iterate_succ, iterate_zero, step, if_neg even]
      omega

/-- Universal convergence on the odd side of this normalized family
would settle convergence for every positive integer. -/
theorem normalized_tail_convergence_iff :
    (∀ u : Nat, u%2=1 → ReachesCycle (729*u-10)) ↔
      ∀ n : Nat, 0<n → ReachesCycle n := by
  constructor
  · intro all n pos
    obtain ⟨t, _, unit⟩ := reaches_unit n pos
    obtain ⟨u, odd, j, joins⟩ := normalized_tail_ancestor (iterate n t) unit
    exact reaches_cycle_of_merge n _ t j joins.symm (all u odd)
  · intro all u odd
    exact all (729*u-10) (by omega)

/-- Actual even parameters retain a ternary restriction on this tail. -/
theorem actual_even_tail_mod_three (m u : Nat) (even : m%2=0)
    (form : CollatzMersenneHardLift.hardDigits m 0 5+1=64*u) :
    u%3=2 := by
  obtain ⟨q, _, digits⟩ := CollatzMersenneHardLift.even_parameter_normalization m even
  rw [digits] at form
  omega

/-- Every finite prefix of a positive odd normalized tail occurs in
this shell for an actual even hard Mersenne parameter. -/
theorem actual_even_tail_prefix (w u : Nat) (odd : u%2=1) :
    ∃ m, m%2=0 ∧ ∃ v, v%2=1 ∧
      v%2^(w+1)=u%2^(w+1) ∧ CollatzMersenneHardLift.hardDigits m 0 5+1=64*v := by
  let p := (2:Nat)^(w+1)
  let residue := u%p
  let target := 64*residue-1
  have evenP : p%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have pPos : 0<p := Nat.pow_pos (by decide)
  have modTwo : residue%2=1 := by
    dsimp [residue]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero evenP), odd]
  have residuePos : 0<residue := by omega
  have targetOdd : target%2=1 := by dsimp [target]; omega
  have width : 2^(w+6+1)=64*p := by
    rw [show w+6+1=6+(w+1) by omega, Nat.pow_add]
  have small : target < 64*p := by
    have h := Nat.mod_lt u pPos
    dsimp [target, residue]
    omega
  obtain ⟨m, _, parity, matchDigits⟩ :=
    CollatzMersenneHardLift.realize_even_base (w+6) target targetOdd
  let z := CollatzMersenneHardLift.hardDigits m 0 5
  change z%2^(w+6+1)=target%2^(w+6+1) at matchDigits
  rw [width, Nat.mod_eq_of_lt small] at matchDigits
  let v := residue+p*(z/(64*p))
  have vResidue : v%p=residue := by
    dsimp [v, residue]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have vOdd : v%2=1 := by
    have split := Nat.mod_mod_of_dvd v (Nat.dvd_of_mod_eq_zero evenP)
    rw [vResidue, modTwo] at split
    exact split.symm
  refine ⟨m, parity, v, vOdd, vResidue, ?_⟩
  change z+1=64*v
  have zForm := Nat.mod_add_div z (64*p)
  rw [matchDigits] at zForm
  dsimp [target] at zForm
  dsimp only [v]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

end CollatzShadowTailTest
