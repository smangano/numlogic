import CollatzRunDescent

/-!
# Exact coalescence and late-descent certificates

This file checks the reusable symbolic merge rule and the modular inequality
used in the three-candidate construction in CollatzSurvivorExperiments.wls.

Build the small dependency chain from the project root with Lean 4.29:

```sh
build_dir=$(mktemp -d)
lean -o "$build_dir/CollatzDescent.olean" CollatzDescent.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/CollatzRunDescent.olean" CollatzRunDescent.lean
LEAN_PATH="$build_dir" lean CollatzCoalescence.lean
```
-/

namespace CollatzCoalescence

open CollatzDescent CollatzRunDescent

/-- If `z ≡ 3 (mod 4)`, the two even values `z-1` and `3z-1`
halve and then take opposite branches into the same value. -/
theorem merge_two_steps (z : Nat) (residue : z % 4 = 3) :
    iterate (3 * z - 1) 2 = iterate (z - 1) 2 := by
  let u := z / 4
  have zform : z = 4 * u + 3 := by
    dsimp [u]
    have h := Nat.mod_add_div z 4
    omega
  have high : 3 * z - 1 = 2 * (2 * (3 * u + 2)) := by omega
  have low : z - 1 = 2 * (1 + 2 * u) := by omega
  rw [high, low]
  simp only [iterate_succ, step_two_mul, step_one_add_two_mul, iterate_zero]

/-- With `r=j+1`, the starts `2^r*q-1` and its even neighbour both
merge after `r+2` steps when `3^(r-1)*q ≡ 3 (mod 4)`. -/
theorem adjacent_merge (q j : Nat) (hq : 0 < q)
    (residue : (3 ^ j * q) % 4 = 3) :
    iterate (2 ^ (j+1) * q - 1) (j+1+2) =
      iterate (2 ^ (j+1) * q - 2) (j+1+2) := by
  have hp : 0 < 2 ^ j * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have evenInput : 2 ^ (j+1) * q - 2 = 2 * (2 ^ j * q - 1) := by
    have h : (2 : Nat) ^ (j+1) * q = 2 * (2 ^ j * q) := by
      rw [Nat.pow_succ]
      ac_rfl
    omega
  have oddEnd : 3 ^ (j+1) * q - 1 = 3 * (3 ^ j * q) - 1 := by
    rw [Nat.pow_succ]
    ac_rfl
  rw [iterate_add_steps (2 ^ (j+1) * q - 1) (j+1) 2,
    iterate_add_steps (2 ^ (j+1) * q - 2) (j+1) 2,
    iterate_two_pow_mul_sub_one q (j+1) hq, oddEnd, evenInput,
    iterate_succ (2 * (2 ^ j * q - 1)) j, step_two_mul, iterate_two_pow_mul_sub_one q j hq]
  exact merge_two_steps (3 ^ j * q) residue

/-- The smaller start can be taken to be `(n-1)/2`, because the first
step of the even neighbour only removes a factor of two. -/
theorem merge_with_lower_bucket (q j : Nat) (hq : 0 < q)
    (residue : (3 ^ j * q) % 4 = 3) :
    iterate (2 ^ (j+1) * q - 1) (j+1+2) =
      iterate (2 ^ j * q - 1) (j+2) := by
  rw [adjacent_merge q j hq residue]
  have h : (2 : Nat) ^ (j+1) * q = 2 * (2 ^ j * q) := by
    rw [Nat.pow_succ]
    ac_rfl
  have hp : 0 < 2 ^ j * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have evenInput : 2 ^ (j+1) * q - 2 = 2 * (2 ^ j * q - 1) := by omega
  rw [evenInput, show j+1+2 = (j+2)+1 by omega, iterate_succ, step_two_mul]

/-- An even state congruent to 4 modulo 6 and its odd alternate
predecessor map to the same value. -/
theorem alternate_predecessor (q : Nat) :
    step (6*q+4) = step (2*q+1) := by
  rw [show 6*q+4 = 2*(3*q+2) by omega, show 2*q+1 = 1+2*q by omega,
    step_two_mul, step_one_add_two_mul]

def ReachesCycle (n : Nat) : Prop :=
  ∃ t, iterate n t = 1 ∨ iterate n t = 2

theorem cycle_closed (n r : Nat) (inCycle : n = 1 ∨ n = 2) :
    iterate n r = 1 ∨ iterate n r = 2 := by
  induction r generalizing n with
  | zero => exact inCycle
  | succ r ih =>
    rw [iterate_succ]
    apply ih
    rcases inCycle with h | h
    · rw [h]; decide
    · rw [h]; decide

/-- Reaching a shared value transfers eventual convergence even if the
smaller start reached the terminal cycle before the point of coalescence. -/
theorem reaches_cycle_of_merge (n m t u : Nat)
    (merge : iterate n t = iterate m u) (small : ReachesCycle m) :
    ReachesCycle n := by
  obtain ⟨r, hr⟩ := small
  refine ⟨t+r, ?_⟩
  rw [iterate_add_steps, merge, ← iterate_add_steps, Nat.add_comm u r,
    iterate_add_steps]
  exact cycle_closed (iterate m r) u hr

/-- Arithmetic gap for a window of three consecutive inverse residues.
If both later residues are in the upper half of their range, the third is
larger than `19/18` times its half-modulus `2Q`. -/
theorem three_residue_candidates (Q q₀ q₁ q₂ : Nat)
    (positive : 0 < Q) (q₀hi : Q < q₀) (q₁hi : 2*Q < q₁) (q₂hi : 2*Q < q₂)
    (first : 3*q₁ % (2*Q) = q₀) (second : 3*q₂ % (4*Q) = q₁) :
    19*Q < 9*q₂ := by
  have firstQuo : 3 ≤ 3*q₁ / (2*Q) :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have secondQuo : 1 ≤ 3*q₂ / (4*Q) :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have firstMul := Nat.mul_le_mul_left (2*Q) firstQuo
  have secondMul := Nat.mul_le_mul_left (4*Q) secondQuo
  have firstEq := Nat.mod_add_div (3*q₁) (2*Q)
  have secondEq := Nat.mod_add_div (3*q₂) (4*Q)
  rw [first] at firstEq
  rw [second] at secondEq
  omega

/-- Every even-width all-one input merges with the next smaller all-one
input, which has one fewer bit. -/
theorem even_width_all_ones_merge (d : Nat) :
    iterate (2 ^ (2*d+2) - 1) (2*d+4) =
      iterate (2 ^ (2*d+1) - 1) (2*d+3) := by
  have hpow : 3 ^ (2*d+1) % 4 = 3 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [show 2 * (d+1) + 1 = (2*d+1) + 2 by omega, Nat.pow_add, Nat.mul_mod, ih]
  simpa using merge_with_lower_bucket 1 (2*d+1) (by decide) (by simpa using hpow)

example : iterate 63 8 = iterate 31 7 ∧ iterate 63 8 = 182 := by decide
example : iterate 79 6 = iterate 39 5 ∧ iterate 79 6 = 101 := by decide

end CollatzCoalescence
