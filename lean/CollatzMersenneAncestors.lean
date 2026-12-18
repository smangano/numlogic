import CollatzCoalescence

namespace CollatzMersenneAncestors

open CollatzDescent

private theorem iterate_zero_start (t : Nat) : iterate 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ, show step 0 = 0 by decide, ih]

/-- Remove a multiple of the output slope while keeping a positive endpoint.
The resulting input still follows the same parity word. -/
theorem lift_ancestor_from_positive (a t q z : Nat) (positive : 0<z)
    (ends : iterate a t = z+3^(oddCount a t)*q) :
    ∃ b, iterate b t = z ∧ a = b+2^t*q ∧ oddCount b t = oddCount a t := by
  induction t generalizing a q with
  | zero => exact ⟨z, rfl, by simpa using ends, rfl⟩
  | succ t ih =>
    have tailEnds : iterate (step a) t =
        z+3^(oddCount (step a) t)*(stepScale a*q) := by
      rw [iterate_succ, oddCount_succ, Nat.pow_add, ← stepScale_eq_pow] at ends
      rw [ends]
      ac_rfl
    obtain ⟨tail, tailEnd, prevShift, _⟩ := ih (step a) (stepScale a*q) tailEnds
    have tailPos : 0<tail := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, iterate_zero_start] at tailEnd
      omega
    let k := 2^t*q
    have eqShift : step a = tail+stepScale a*k := by
      rw [prevShift]
      dsimp [k]
      ac_rfl
    have fit : 2*k ≤ a := by
      by_cases even : a%2=0
      · simp [step, stepScale, even] at eqShift
        omega
      · simp [step, stepScale, even] at eqShift
        omega
    let b := a-2*k
    have evenShift : a = b+2*k := by dsimp [b]; omega
    have scaleEq : stepScale a = stepScale b := by
      conv => lhs; rw [evenShift]
      simp [stepScale, Nat.add_mul_mod_self_left]
    have next : step b = tail := by
      have tmp := eqShift
      conv at tmp => lhs; rw [evenShift, step_add_two_mul]
      rw [scaleEq] at tmp
      omega
    have inputEq : a = b+2^(t+1)*q := by
      rw [evenShift]
      dsimp [k]
      rw [Nat.pow_succ]
      ac_rfl
    refine ⟨b, by rw [iterate_succ, next, tailEnd], inputEq, ?_⟩
    conv => rhs; rw [inputEq, oddCount_add_pow_mul]

theorem lift_ancestor_from_one (a t q : Nat)
    (ends : iterate a t = 1+3^(oddCount a t)*q) :
    ∃ b, iterate b t = 1 ∧ a = b+2^t*q ∧ oddCount b t = oddCount a t :=
  lift_ancestor_from_positive a t q 1 (by decide) ends

theorem positive_of_positive_endpoint (a t : Nat) (positive : 0<iterate a t) : 0<a := by
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, iterate_zero_start] at positive
  omega

/-- A target congruent to 1 modulo 3^S has no smaller positive ancestor
along any path with at most S odd steps, regardless of the even steps. -/
theorem no_smaller_ancestor (a t S q : Nat)
    (budget : oddCount a t ≤ S) (ends : iterate a t = 1+3^S*q) :
    iterate a t ≤ a := by
  let s := oddCount a t
  let u := 3^(S-s)*q
  have endsSmall : iterate a t = 1+3^s*u := by
    rw [ends]
    dsimp [u]
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le budget]
  obtain ⟨b, hone, hs, hc⟩ := lift_ancestor_from_one a t u endsSmall
  have pos : 0<b := positive_of_positive_endpoint b t (by rw [hone]; decide)
  have scaled := scaled_input_le_iterate b t
  rw [hone, Nat.mul_one, hc] at scaled
  have le : 3^s ≤ 2^t := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) scaled
  have next := Nat.mul_le_mul_right u le
  rw [endsSmall, hs]
  omega

private theorem cube_one_add (x : Nat) :
    (1+x)^3 = 1+3*x*(1+x)+x*x*x := by
  rw [show (3:Nat) = 2+1 by decide, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Lifting the period of 2 from modulo 3 to modulo higher powers of 3. -/
private theorem two_pow_three_period (s : Nat) :
    ∃ u, 2^(2*3^s) = 1+3^(s+1)*u := by
  induction s with
  | zero => exact ⟨1, by decide⟩
  | succ s ih =>
    obtain ⟨u, hu⟩ := ih
    let v := 3^(s+1)*u
    have split : 2*3^(s+1) = (2*3^s)*3 := by rw [Nat.pow_succ, Nat.mul_assoc]
    refine ⟨u*(1+v+3^s*u*v), ?_⟩
    rw [split, Nat.pow_mul, hu]
    change (1+v)^3 = _
    rw [cube_one_add]
    have first : 3*v*(1+v) = 3^(s+1+1)*(u*(1+v)) := by
      change 3*(3^(s+1)*u)*(1+v) = _
      rw [Nat.pow_succ _ (s+1)]
      ac_rfl
    have second : v*v*v = 3^(s+1+1)*(u*(3^s*u*v)) := by
      change (3^(s+1)*u)*(3^s*3*u)*v = _
      rw [Nat.pow_succ _ (s+1)]
      ac_rfl
    rw [first, second]
    simp only [Nat.mul_add, Nat.add_assoc]

/-- The exponent class `1+2*3^s*k` yields Mersenne starts congruent to
1 modulo `3^(s+1)`. -/
theorem mersenne_succ_congruence (s k : Nat) :
    ∃ q, 2^(1+2*3^s*k) = 2+3^(s+1)*q := by
  have raised (j : Nat) : ∃ u, (2^(2*3^s))^j = 1+3^(s+1)*u := by
    obtain ⟨v, hv⟩ := two_pow_three_period s
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨v+w+3^(s+1)*w*v, ?_⟩
      rw [Nat.pow_succ, hw, hv]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_left_comm w (3^(s+1))]
      omega
  obtain ⟨u, hu⟩ := raised k
  refine ⟨2*u, ?_⟩
  rw [Nat.pow_add, Nat.pow_mul, hu, Nat.pow_one, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_left_comm 2]

/-- For each budget `s+1`, the odd exponents `1+2*3^s*k` give
infinitely many Mersenne targets without a smaller ancestor in that budget. -/
theorem mersenne_no_smaller_ancestor (s k a t : Nat)
    (budget : oddCount a t ≤ s+1)
    (ends : iterate a t = 2^(1+2*3^s*k)-1) :
    iterate a t ≤ a := by
  obtain ⟨q, congruent⟩ := mersenne_succ_congruence s k
  apply no_smaller_ancestor a t (s+1) q budget
  rw [ends, congruent]
  omega

/-- One finite affine calculation certifies an entire class of exponents. -/
structure AncestorRule where
  residue : Nat
  period : Nat
  depth : Nat
  base : Nat
  deriving DecidableEq, Repr

def AncestorRule.modulus (rule : AncestorRule) : Nat :=
  3^(oddCount rule.base rule.depth)

def AncestorRule.target (rule : AncestorRule) : Nat :=
  iterate rule.base rule.depth

def AncestorRule.valid (rule : AncestorRule) : Prop :=
  0 < rule.base ∧ rule.base < rule.target ∧ 2^rule.depth ≤ rule.modulus ∧
  2^rule.period % rule.modulus = 1 ∧ 2^rule.residue % rule.modulus = rule.target+1

instance (rule : AncestorRule) : Decidable rule.valid := by
  unfold AncestorRule.valid
  infer_instance

theorem apply_rule (rule : AncestorRule) (check : rule.valid) (q : Nat) :
    ∃ a, 0<a ∧ a<2^(rule.residue+rule.period*q)-1 ∧
      iterate a rule.depth = 2^(rule.residue+rule.period*q)-1 := by
  obtain ⟨pos, less, slope, cycle, seed⟩ := check
  let r := rule.residue+rule.period*q
  let d := rule.modulus
  let output := rule.target
  let k := 2^r/d
  have congruence : 2^r%d = output+1 := by
    dsimp [r]
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2^rule.period) q d, cycle]
    simpa [Nat.mod_mod, output, d] using seed
  have powerEq := Nat.mod_add_div (2^r) d
  rw [congruence] at powerEq
  have target : 2^r-1 = output+d*k := by dsimp [k]; omega
  have lift := iterate_add_pow_mul rule.base k rule.depth
  change iterate (rule.base+2^rule.depth*k) rule.depth = output+d*k at lift
  refine ⟨rule.base+2^rule.depth*k, by omega, ?_, lift.trans target.symm⟩
  rw [target]
  have le := Nat.mul_le_mul_right k slope
  change rule.base < output at less
  change 2^rule.depth*k ≤ d*k at le
  omega

/-- Disjoint exponent classes found by enumerating reverse words of length at most 11. -/
def rules : List AncestorRule := [
  ⟨5, 6, 3, 3⟩,
  ⟨13, 54, 6, 7⟩,
  ⟨253, 486, 9, 303⟩,
  ⟨103, 486, 9, 423⟩,
  ⟨825, 1458, 11, 191⟩,
  ⟨835, 1458, 11, 927⟩,
  ⟨733, 1458, 11, 2031⟩,
  ⟨919, 1458, 11, 303⟩,
  ⟨1009, 1458, 11, 935⟩,
  ⟨415, 1458, 11, 859⟩,
  ⟨373, 1458, 11, 1095⟩,
  ⟨265, 1458, 11, 1019⟩
]

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 4096 in
theorem rules_verified : rules.all (fun rule => decide rule.valid) = true := by
  decide

theorem certified_rule (rule : AncestorRule) (member : rule ∈ rules) (q : Nat) :
    ∃ a, 0<a ∧ a<2^(rule.residue+rule.period*q)-1 ∧
      iterate a rule.depth = 2^(rule.residue+rule.period*q)-1 := by
  have verified := (List.all_eq_true.mp rules_verified) rule member
  exact apply_rule rule (of_decide_eq_true verified) q

/-- A certified class cannot contain the least positive input missing the cycle. -/
theorem certified_rule_reaches_cycle (rule : AncestorRule) (member : rule ∈ rules) (q : Nat)
    (smallerReaches : ∀ a, 0<a → a<2^(rule.residue+rule.period*q)-1 →
      CollatzCoalescence.ReachesCycle a) :
    CollatzCoalescence.ReachesCycle (2^(rule.residue+rule.period*q)-1) := by
  obtain ⟨a, pos, smaller, reaches⟩ := certified_rule rule member q
  exact CollatzCoalescence.reaches_cycle_of_merge _ a 0 rule.depth
    (by simpa using reaches.symm) (smallerReaches a pos smaller)

/-- A six-step inverse reduction beyond the class 5 modulo 6. -/
theorem thirteen_mod_fifty_four (q : Nat) :
    ∃ a, 0<a ∧ a<2^(13+54*q)-1 ∧ iterate a 6 = 2^(13+54*q)-1 := by
  exact certified_rule ⟨13,54,6,7⟩ (by decide) q

end CollatzMersenneAncestors
