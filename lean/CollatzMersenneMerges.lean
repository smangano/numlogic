import CollatzRunDescent

/-!
# Uniform reductions between all-ones Collatz starts

Each verified row gives an exact merger with a shorter odd-width all-ones
start. Both orbits first run through their initial odd blocks. The row
then certifies equality of the affine maps for the next `tail` steps.
The finite set of rows is produced by CollatzMersenneExperiments.wls.

To check from the project root with Lean 4.29:

```sh
build_dir=$(mktemp -d)
lean -o "$build_dir/CollatzDescent.olean" CollatzDescent.lean
LEAN_PATH="$build_dir" lean -o "$build_dir/CollatzRunDescent.olean" CollatzRunDescent.lean
LEAN_PATH="$build_dir" lean CollatzMersenneMerges.lean
```
-/

namespace CollatzMersenneMerges

open CollatzDescent CollatzRunDescent

def mersenne (r : Nat) : Nat := 2^r - 1

/-- Repeated squaring keeps the integers in a residue calculation small
even when the exponent cannot be used to construct the full power. -/
def powerMod (base modulus exponent : Nat) : Nat :=
  if exponent = 0 then 1 % modulus
  else
    let half := powerMod base modulus (exponent / 2)
    (half * half * base^(exponent%2)) % modulus
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powerMod_eq (base modulus exponent : Nat) :
    powerMod base modulus exponent = base^exponent % modulus := by
  rw [powerMod]
  split
  · rename_i zero
    simp [zero]
  · rename_i positive
    rw [powerMod_eq base modulus (exponent/2)]
    let power := base^(exponent/2)
    change ((power%modulus)*(power%modulus)*base^(exponent%2))%modulus =
      base^exponent%modulus
    rw [Nat.mul_mod ((power%modulus)*(power%modulus)) _ _,
      ← Nat.mul_mod power power modulus, ← Nat.mul_mod (power*power) _ _]
    have splitExponent : exponent/2*2 + exponent%2 = exponent := by
      have division := Nat.mod_add_div exponent 2
      omega
    rw [← Nat.pow_two]
    dsimp [power]
    rw [← Nat.pow_mul, ← Nat.pow_add, splitExponent]
termination_by exponent
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

structure MergeRule where
  residue : Nat
  period : Nat
  gap : Nat
  tail : Nat
  base : Nat

/-- Check an exponent period, the residue of the smaller peak plus one,
and equality of both the constant and slope of the two affine maps. -/
def valid (rule : MergeRule) : Prop :=
  0 < rule.gap ∧ rule.gap < rule.residue ∧ 0 < rule.base ∧
  3 ^ rule.period % 2 ^ rule.tail = 1 ∧
  3 ^ (rule.residue - rule.gap) % 2 ^ rule.tail = rule.base ∧
  iterate (3 ^ rule.gap * rule.base - 1) rule.tail = iterate (rule.base - 1) rule.tail ∧
  3 ^ (oddCount (3 ^ rule.gap * rule.base - 1) rule.tail) * 3 ^ rule.gap =
    3 ^ (oddCount (rule.base - 1) rule.tail)

instance (rule : MergeRule) : Decidable (valid rule) := by unfold valid; infer_instance

private theorem pow_mod_period (p m b u : Nat)
    (cycle : 3^p % m = 1) :
    3^(b+p*u) % m = 3^b % m := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3^p) u m, cycle]
  simp

private theorem lift_peak_merge (a factor t q : Nat) (ha : 0 < a) (hf : 0 < factor)
    (sameEndpoint : iterate (factor*a-1) t = iterate (a-1) t)
    (sameSlope : 3^(oddCount (factor*a-1) t) * factor = 3^(oddCount (a-1) t)) :
    iterate (factor*(a+2^t*q)-1) t = iterate (a+2^t*q-1) t := by
  have hfa : 0 < factor*a := Nat.mul_pos hf ha
  have hi : factor*(a+2^t*q)-1 = (factor*a-1)+2^t*(factor*q) := by
    rw [Nat.mul_add]
    have hs : factor*(2^t*q) = 2^t*(factor*q) := by ac_rfl
    rw [hs]
    omega
  have lo : a+2^t*q-1 = (a-1)+2^t*q := by omega
  rw [hi, lo, iterate_add_pow_mul, iterate_add_pow_mul, sameEndpoint,
    ← Nat.mul_assoc, sameSlope]

/-- Every nonnegative exponent lift of a valid row has the same merger. -/
theorem apply_rule (rule : MergeRule) (h : valid rule) (q : Nat) :
    let r := rule.residue + rule.period*q
    iterate (mersenne r) (r+rule.tail) =
      iterate (mersenne (r-rule.gap)) (r-rule.gap+rule.tail) := by
  obtain ⟨gapPos, gapSmall, basePos, cycle, residue, endpoint, slope⟩ := h
  let r := rule.residue + rule.period*q
  change iterate (mersenne r) (r+rule.tail) =
    iterate (mersenne (r-rule.gap)) (r-rule.gap+rule.tail)
  have gapLe : rule.gap ≤ r := by dsimp [r]; omega
  have exponent : r-rule.gap = rule.residue-rule.gap+rule.period*q := by dsimp [r]; omega
  have remainder : 3^(r-rule.gap) % 2^rule.tail = rule.base := by
    rw [exponent, pow_mod_period _ _ _ _ cycle, residue]
  have splitPeak : 3^(r-rule.gap) =
      rule.base+2^rule.tail*(3^(r-rule.gap)/2^rule.tail) := by
    rw [← remainder]
    exact (Nat.mod_add_div _ _).symm
  have ratio : 3^r = 3^rule.gap * 3^(r-rule.gap) := by
    conv => lhs; rw [← Nat.add_sub_of_le gapLe, Nat.pow_add]
  have oddPeak (e : Nat) : iterate (mersenne e) e = 3^e-1 := by
    simpa [mersenne] using iterate_two_pow_mul_sub_one 1 e (by decide)
  rw [iterate_add_steps (mersenne r) r rule.tail,
    iterate_add_steps (mersenne (r-rule.gap)) (r-rule.gap) rule.tail,
    oddPeak, oddPeak, ratio]
  rw [splitPeak]
  exact lift_peak_merge _ _ _ _ basePos (Nat.pow_pos (by decide)) endpoint slope

/-- Rows that first become available by 15 steps after the initial rise.
Fields are (exponent residue, period, exponent gap, steps, peak residue). -/
def rules : List MergeRule :=
  [⟨31, 64, 2, 8, 147⟩,
   ⟨79, 128, 2, 9, 211⟩,
   ⟨111, 256, 2, 10, 595⟩,
   ⟨199, 256, 2, 10, 499⟩,
   ⟨263, 512, 2, 11, 1267⟩,
   ⟨303, 512, 2, 11, 851⟩,
   ⟨323, 512, 2, 11, 771⟩,
   ⟨135, 1024, 2, 12, 3827⟩,
   ⟨423, 1024, 2, 12, 3699⟩,
   ⟨451, 1024, 2, 12, 259⟩,
   ⟨943, 1024, 2, 12, 2387⟩,
   ⟨195, 2048, 2, 13, 1283⟩,
   ⟨627, 2048, 2, 13, 4163⟩,
   ⟨631, 2048, 2, 13, 1331⟩,
   ⟨1191, 2048, 2, 13, 4723⟩,
   ⟨1415, 2048, 2, 13, 6899⟩,
   ⟨1711, 2048, 2, 13, 3411⟩,
   ⟨1795, 2048, 2, 13, 1027⟩,
   ⟨115, 4096, 2, 14, 6211⟩,
   ⟨175, 4096, 2, 14, 9555⟩,
   ⟨383, 4096, 2, 14, 1043⟩,
   ⟨659, 4096, 2, 14, 11203⟩,
   ⟨731, 4096, 2, 14, 10147⟩,
   ⟨1289, 4096, 2, 14, 13451⟩,
   ⟨1699, 4096, 2, 14, 4483⟩,
   ⟨1703, 4096, 2, 14, 2675⟩,
   ⟨2047, 4096, 4, 14, 14395⟩,
   ⟨2087, 4096, 2, 14, 13427⟩,
   ⟨2167, 4096, 2, 14, 3379⟩,
   ⟨2755, 4096, 2, 14, 15619⟩,
   ⟨2951, 4096, 2, 14, 755⟩,
   ⟨3331, 4096, 2, 14, 11267⟩,
   ⟨259, 8192, 2, 15, 23555⟩,
   ⟨675, 8192, 2, 15, 24963⟩,
   ⟨695, 8192, 2, 15, 3123⟩,
   ⟨1139, 8192, 2, 15, 2115⟩,
   ⟨1683, 8192, 2, 15, 7107⟩,
   ⟨1731, 8192, 2, 15, 19715⟩,
   ⟨2843, 8192, 2, 15, 7843⟩,
   ⟨3191, 8192, 2, 15, 32051⟩,
   ⟨3247, 8192, 2, 15, 13651⟩,
   ⟨3257, 8192, 2, 15, 17867⟩,
   ⟨3647, 8192, 4, 15, 28475⟩,
   ⟨3763, 8192, 2, 15, 5955⟩,
   ⟨3959, 8192, 2, 15, 20787⟩,
   ⟨4775, 8192, 2, 15, 6771⟩,
   ⟨5119, 8192, 4, 15, 18491⟩,
   ⟨5123, 8192, 2, 15, 12291⟩,
   ⟨5567, 8192, 2, 15, 15123⟩,
   ⟨5589, 8192, 2, 15, 11483⟩,
   ⟨5775, 8192, 2, 15, 18899⟩,
   ⟨6003, 8192, 2, 15, 23619⟩,
   ⟨6409, 8192, 2, 15, 9355⟩,
   ⟨7143, 8192, 2, 15, 32115⟩,
   ⟨7207, 8192, 2, 15, 25715⟩,
   ⟨7551, 8192, 2, 15, 5139⟩,
   ⟨7899, 8192, 2, 15, 30627⟩,
   ⟨8071, 8192, 2, 15, 13043⟩]

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem rules_verified : rules.all (fun rule => decide (valid rule)) = true := by
  decide

theorem certified_rule (rule : MergeRule) (member : rule ∈ rules) (q : Nat) :
    let r := rule.residue + rule.period*q
    iterate (mersenne r) (r+rule.tail) =
      iterate (mersenne (r-rule.gap)) (r-rule.gap+rule.tail) :=
  apply_rule rule (of_decide_eq_true (List.all_eq_true.mp rules_verified rule member)) q

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
/-- In the shell `v₂(r+1) = 11`, gap four merges one step after the
forced halvings end. -/
theorem exact_shell_eleven (q : Nat) :
    let r := 2047 + 4096 * q
    iterate (mersenne r) (r+14) = iterate (mersenne (r-4)) (r-4+14) := by
  let rule : MergeRule := ⟨2047, 4096, 4, 14, 14395⟩
  exact apply_rule rule (by decide) q

/-- The gap-four word also works with a common cofactor, as long as the
smaller shifted crest has the same residue. -/
theorem gap_four_crest_merger (q : Nat) :
    iterate (81 * (14395 + 2 ^ 14 * q) - 1) 14 =
      iterate (14395 + 2 ^ 14 * q - 1) 14 := by
  exact lift_peak_merge 14395 81 14 q (by decide) (by decide) (by decide) (by decide)

def gapFourCrestResidues : List Nat := [2431, 3315, 7293, 9945, 10417, 14395]

/-- The six exact fourteen-step words for the gap-four crest pair. -/
theorem gap_four_crest_merger_of_mem (b q : Nat) (member : b ∈ gapFourCrestResidues) :
    iterate (81 * (b + 2 ^ 14 * q) - 1) 14 =
      iterate (b + 2 ^ 14 * q - 1) 14 := by
  simp [gapFourCrestResidues] at member
  rcases member with h | h | h | h | h | h <;> subst b <;>
    exact lift_peak_merge _ 81 14 q (by decide) (by decide) (by decide) (by decide)

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- In the shell `v₂(r+1) = 15`, gap six merges one step after the
forced halvings end. -/
theorem exact_shell_fifteen (q : Nat) :
    let r := 32767 + 65536 * q
    iterate (mersenne r) (r+18) = iterate (mersenne (r-6)) (r-6+18) := by
  let rule : MergeRule := ⟨32767, 65536, 6, 18, 7971⟩
  exact apply_rule rule (by decide) q

/-- The first odd class found reduces its exponent by two after eight
steps beyond the common form of the initial rise. -/
theorem thirty_one_mod_sixty_four (q : Nat) :
    iterate (mersenne (31+64*q)) (31+64*q+8) =
      iterate (mersenne (29+64*q)) (29+64*q+8) := by
  have h := apply_rule ⟨31, 64, 2, 8, 147⟩ (by decide) q
  dsimp only at h
  have diff : 31+64*q-2 = 29+64*q := by omega
  simpa only [diff] using h

private theorem iterate_two_positive (t : Nat) : 0 < iterate 2 t := by
  have cycle : ∀ n, (n = 1 ∨ n = 2) → iterate n t = 1 ∨ iterate n t = 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro n hn
      rw [iterate_succ]
      apply ih
      rcases hn with h | h <;> rw [h] <;> decide
  have endState := cycle 2 (Or.inr rfl)
  omega

/-- If the larger exponent is r+2 and 3^(r+1) is 1 modulo 2^(t+2),
the smaller all-ones start's post-rise orbit stays strictly below the
larger one's at this suffix horizon. Any earlier equal-length merger
would persist, so this also rules out all earlier suffix times. -/
theorem gap_two_obstruction (r t q : Nat)
    (resonance : 3^(r+1) = 1+2^(t+2)*q) :
    iterate (3^r-1) (t+2) < iterate (3^(r+2)-1) (t+2) := by
  have three : 3*3^r = 1+4*(2^t*q) := by
    rw [Nat.mul_comm 3 (3^r), ← Nat.pow_succ, resonance, Nat.pow_add,
      show (2:Nat)^2 = 4 by decide]
    ac_rfl
  have zmod : 3^r % 4 = 3 := by omega
  let u := 3^r / 4
  have zform : 3^r = 4*u+3 := by
    dsimp [u]
    have h := Nat.mod_add_div (3^r) 4
    omega
  have lowEven : 3^r-1 = 2*(1+2*u) := by omega
  have lowBurst : iterate (3^r-1) 2 = 2^t*q := by
    rw [lowEven]
    simp only [iterate_succ, step_two_mul, step_one_add_two_mul, iterate_zero]
    omega
  have lo : iterate (3^r-1) (t+2) = q := by
    rw [Nat.add_comm t 2, iterate_add_steps (3^r-1) 2 t, lowBurst, iterate_two_pow_mul]
  have hi : 3^(r+2)-1 = 2+2^(t+2)*(3*q) := by
    rw [show r+2 = (r+1)+1 by omega, Nat.pow_succ, resonance, Nat.add_mul]
    have h : 2^(t+2)*q*3 = 2^(t+2)*(3*q) := by ac_rfl
    rw [h]
    omega
  rw [lo, hi, iterate_add_pow_mul]
  have pos := iterate_two_positive (t+2)
  have hp : 0 < (3:Nat)^oddCount 2 (t+2) := Nat.pow_pos (by decide)
  have hmul := Nat.mul_le_mul_right (3*q) (show 1 ≤ (3:Nat)^oddCount 2 (t+2) by omega)
  omega


/-- A power of three repeats modulo every power of two. This period
need only be a multiple of the least period. -/
theorem period_witness (t : Nat) :
    ∃ w, 3^(2^(t+1)) = 1+2^(t+2)*w := by
  induction t with
  | zero => exact ⟨2, by decide⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    let b := 2^(t+1)*w
    have h₁ : 2^(t+2)*w = 2*b := by dsimp [b]; rw [Nat.pow_succ]; ac_rfl
    have h₂ : (1+2*b)^2 = 1+4*(b+b*b) := by
      have square : (2*b)*(2*b) = 4*(b*b) := by
        rw [show 4 = 2*2 by decide]
        ac_rfl
      calc
        (1+2*b)^2 = 1+2*b+2*b+(2*b)*(2*b) := by
          simp [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.add_assoc]
        _ = 1+4*b+4*(b*b) := by rw [square]; omega
        _ = 1+4*(b+b*b) := by rw [Nat.mul_add, Nat.add_assoc]
    refine ⟨w+2^(t+1)*w*w, ?_⟩
    calc
      3^(2^(t+1+1)) = (3^(2^(t+1)))^2 := by rw [Nat.pow_succ 2 (t+1), Nat.pow_mul]
      _ = (1+2*b)^2 := by rw [hw, h₁]
      _ = 1+4*(b+b*b) := h₂
      _ = 1+2^(t+1+2)*(w+2^(t+1)*w*w) := by
        dsimp [b]
        rw [Nat.pow_add 2 (t+1) 2, Nat.mul_add, Nat.mul_add]
        congr 1
        congr 1 <;> ac_rfl

/-- For any fixed suffix horizon of at least two steps, infinitely many
odd exponents evade synchronized merging to the preceding odd exponent. -/
theorem no_fixed_gap_two_horizon (t m : Nat) :
    let r := 2^(t+1)*(m+1)-1
    (r+2) % 2 = 1 ∧
      ∀ s ≤ t+2, iterate (3^r-1) s ≠ iterate (3^(r+2)-1) s := by
  dsimp only
  let p := 2^(t+1)
  let r := p*(m+1)-1
  change (r+2) % 2 = 1 ∧ ∀ s ≤ t+2, iterate (3^r-1) s ≠ iterate (3^(r+2)-1) s
  have pp : 0 < p := Nat.pow_pos (by decide)
  have rp : r+1 = p*(m+1) := by dsimp [r]; rw [Nat.mul_succ]; omega
  have evenPow : p = 2*(2^t) := by dsimp [p]; rw [Nat.pow_succ, Nat.mul_comm]
  have oddR : (r+2) % 2 = 1 := by
    rw [evenPow, Nat.mul_assoc] at rp
    omega
  obtain ⟨w, hw⟩ := period_witness t
  have unit : 3^p % 2^(t+2) = 1 := by
    dsimp [p]
    rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have positive : 0 < (2:Nat)^t := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega
  have periodicResidue : 3^(r+1) % 2^(t+2) = 1 := by
    rw [rp, Nat.pow_mul, Nat.pow_mod, unit, Nat.one_pow]
    have positive : 0 < (2:Nat)^t := Nat.pow_pos (by decide)
    exact Nat.mod_eq_of_lt (by rw [Nat.pow_add]; omega)
  have hr := Nat.mod_add_div (3^(r+1)) (2^(t+2))
  rw [periodicResidue] at hr
  have separates := gap_two_obstruction r t _ hr.symm
  refine ⟨oddR, ?_⟩
  intro s hs equal
  have hs' : s+(t+2-s) = t+2 := Nat.add_sub_of_le hs
  have both := congrArg (fun n => iterate n (t+2-s)) equal
  dsimp only at both
  rw [← iterate_add_steps (3^r-1) s (t+2-s),
    ← iterate_add_steps (3^(r+2)-1) s (t+2-s), hs'] at both
  exact (Nat.ne_of_lt separates) both

end CollatzMersenneMerges
