import CollatzMersenneAncestors
import CollatzMersenneRigidity

namespace CollatzRewriteBarrier

open CollatzDescent CollatzRunDescent CollatzMersenneAncestors
open CollatzMersenneObstacle CollatzMersenneRigidity

/-- In the shifted coordinate, apply either affine branch to a formal
input of 2. Its value remains below the value for an all-odd word. -/
private theorem shifted_bound_at_two (n t : Nat) :
    2^t*(iterate n t+1) + 2*3^(oddCount n t) ≤
      3^(oddCount n t)*(n+1) + 2*3^t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    let a := 3^(oddCount (step n) t)
    have upper := Nat.mul_le_mul_left 2 (ih (step n))
    change 2*(2^t*(iterate (step n) t+1)+2*a) ≤
      2*(a*(step n+1)+2*3^t) at upper
    have factor : 2^t*2*(iterate (step n) t+1) =
        2*(2^t*(iterate (step n) t+1)) := by ac_rfl
    have reorder : 2*(a*(step n+1)) = a*(2*(step n+1)) := by ac_rfl
    rw [Nat.mul_add 2 (2^t*(iterate (step n) t+1)) (2*a),
      Nat.mul_add 2 (a*(step n+1)) (2*3^t), reorder] at upper
    rw [iterate_succ, Nat.pow_succ 2 t, factor, Nat.pow_succ 3 t, oddCount_succ]
    by_cases even : n%2=0
    · simp only [if_pos even, Nat.zero_add]
      change _ + 2*a ≤ a*(n+1)+2*(3^t*3)
      have evenValue : a*(2*(step n+1)) = a*(n+1)+a := by
        rw [step_shift_eq_of_even _ even, show n+2=(n+1)+1 by omega,
          Nat.mul_add a (n+1) 1, Nat.mul_one]
      rw [evenValue] at upper
      rw [show 2*(3^t*3)=6*3^t by rw [show (6:Nat)=2*3 by decide]; ac_rfl]
      omega
    · simp only [if_neg even, Nat.pow_add, Nat.pow_one]
      change _ + 2*(3*a) ≤ 3*a*(n+1)+2*(3^t*3)
      have oddValue : a*(2*(step n+1)) = 3*a*(n+1) := by
        rw [step_shift_eq_of_odd _ even]
        ac_rfl
      rw [oddValue] at upper
      have le : a≤3^t := Nat.pow_le_pow_right (by decide) (oddCount_le_steps _ _)
      rw [show 2*(3^t*3)=6*3^t by rw [show (6:Nat)=2*3 by decide]; ac_rfl]
      omega

/-- If a start is 1 modulo a power of 3, a smaller orbit with that odd-step
budget cannot merge anywhere along its initial all-odd run. -/
theorem no_smaller_join_on_odd_run (n m t u S q : Nat)
    (seed : n+1 = 2+3^S*q)
    (rise : 2^t*(iterate n t+1) = 3^t*(n+1))
    (budget : oddCount m u ≤ S)
    (collision : iterate m u = iterate n t) : n≤m := by
  have p3 (k : Nat) : 0<(3:Nat)^k := Nat.pow_pos (by decide)
  by_cases short : u≤t
  · have upper := normalized_upper m u t short
    rw [collision, rise] at upper
    have le := Nat.le_of_mul_le_mul_left upper (p3 t)
    omega
  let v := u-t
  have time : u=v+t := by dsimp [v]; omega
  let b := iterate m v
  let j := oddCount m v
  let k := oddCount b t
  let a := 3^k
  let d := 3^(S-(j+k))*q
  let shift := 3^(t+j)*d
  have split : j+k≤S := by
    rw [time, oddCount_add_steps] at budget
    exact budget
  have nEq : n+1=2+3^(j+k)*d := by
    rw [seed]
    dsimp [d]
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le split]
  have mTail : iterate b t = iterate n t := by
    rwa [time, iterate_add_steps] at collision
  have total : 2^t*(iterate b t+1) = 2*3^t+a*shift := by
    rw [mTail, rise, nEq, Nat.mul_add, Nat.pow_add 3 j k]
    dsimp [a, shift]
    rw [Nat.pow_add 3 t j]
    ac_rfl
  have lower := shifted_bound_at_two b t
  change _ + 2*a ≤ a*(b+1)+2*3^t at lower
  rw [total] at lower
  have lower' : a*(shift+2) ≤ a*(b+1) := by
    rw [Nat.mul_add, Nat.mul_comm a 2]
    omega
  have fits := Nat.le_of_mul_le_mul_left lower' (p3 k)
  let z := b-shift
  have zPos : 0<z := by dsimp [z]; omega
  have bEq : b=z+shift := by dsimp [z]; omega
  obtain ⟨c, exactTail, _⟩ := shifted_affine b t
  rw [total] at exactTail
  change _ = a*(b+1)+c at exactTail
  have upper : a*(z+1) ≤ 2*3^t := by
    rw [bEq, show z+shift+1=(z+1)+shift by omega, Nat.mul_add] at exactTail
    omega
  have bShift : iterate m v = z+3^(oddCount m v)*(3^t*d) := by
    change b = z+3^j*(3^t*d)
    rw [bEq]
    dsimp [shift]
    rw [Nat.pow_add]
    ac_rfl
  obtain ⟨base, baseEnd, inputEq, countEq⟩ :=
    lift_ancestor_from_positive m v (3^t*d) z zPos bShift
  have basePos := positive_of_positive_endpoint base v (by simpa [baseEnd] using zPos)
  obtain ⟨off, exactPrefix, _⟩ := shifted_affine base v
  rw [baseEnd, countEq] at exactPrefix
  change 2^v*(z+1) = 3^j*(base+1)+off at exactPrefix
  have lo : 3^j*(base+1) ≤ 2^v*(z+1) := by omega
  have next := Nat.le_trans (Nat.mul_le_mul_left a lo)
    (by
      rw [Nat.mul_left_comm a (2^v)]
      exact Nat.mul_le_mul_left _ upper)
  have next' : 3^(j+k)*(base+1) ≤ (2^v*3^t)*2 := by
    rw [Nat.pow_add]
    calc
      _ = a*(3^j*(base+1)) := by dsimp [a]; ac_rfl
      _ ≤ 2^v*(2*3^t) := next
      _ = _ := by ac_rfl
  have enough : 3^(j+k) ≤ 2^v*3^t := by
    have half := Nat.mul_le_mul_left (3^(j+k)) (show 2≤base+1 by omega)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans half next') (by decide)
  have displacement := Nat.mul_le_mul_right d enough
  rw [← Nat.mul_assoc] at inputEq
  omega

/-- For a fixed odd-step budget, an explicit infinite class of odd
Mersenne exponents excludes all smaller starts along the whole ascent. -/
theorem mersenne_no_smaller_join_on_ascent (s q t u m : Nat)
    (ht : t≤1+2*3^s*q) (budget : oddCount m u≤s+1)
    (collision : iterate m u = iterate (2^(1+2*3^s*q)-1) t) :
    2^(1+2*3^s*q)-1 ≤ m := by
  let r := 1+2*3^s*q
  obtain ⟨k, hk⟩ := mersenne_succ_congruence s q
  have pow2 (i : Nat) : 0<(2:Nat)^i := Nat.pow_pos (by decide)
  have nPos : 2^r-1+1=2^r := Nat.sub_add_cancel (pow2 r)
  refine no_smaller_join_on_odd_run _ m t u (s+1) k ?_ ?_ budget collision
  · exact nPos.trans hk
  have split : (2:Nat)^r=2^t*2^(r-t) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le ht]
  have path := iterate_two_pow_mul_sub_one (2^(r-t)) t (pow2 (r-t))
  change 2^t*(iterate (2^r-1) t+1) = 3^t*(2^r-1+1)
  rw [nPos, split, path, Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (pow2 _))]
  ac_rfl

/-- A bounded reverse odd-step budget can be excluded through the whole
ascent and a bounded number of steps beyond the peak. -/
theorem mersenne_no_bounded_odd_join_through_peak (s q h t u m : Nat)
    (large : s+1+2*h ≤ 1+2*3^s*q)
    (ht : t ≤ (1+2*3^s*q)+h) (positive : 0 < m)
    (budget : oddCount m u ≤ s+1)
    (collision : iterate m u = iterate (2^(1+2*3^s*q)-1) t) :
    2^(1+2*3^s*q)-1 ≤ m := by
  let r := 1+2*3^s*q
  by_cases ascent : t ≤ r
  · exact mersenne_no_smaller_join_on_ascent s q t u m ascent budget collision
  · apply Nat.le_of_not_gt
    intro smaller
    have tail : t = r+(t-r) := by omega
    have bound := CollatzMersenneObstacle.smaller_join_requires_odd_steps r m (t-r) u
      positive smaller (by simpa only [← tail] using collision.symm)
    change t ≤ r+h at ht
    change s+1+2*h ≤ r at large
    omega

/-- Two unequal-length words give an exact rewrite on an entire residue class. -/
theorem one_step_rewrite (k : Nat) :
    0 < 1024*k+927 ∧ 1024*k+927 < 1458*k+1321 ∧
      iterate (1024*k+927) 10 = iterate (1458*k+1321) 1 := by
  refine ⟨by omega, by omega, ?_⟩
  have left := iterate_add_pow_mul 927 k 10
  have right := iterate_add_pow_mul 1321 (729*k) 1
  change iterate (927+1024*k) 10 = 1982+2187*k at left
  change iterate (1321+2*(729*k)) 1 = 1982+3*(729*k) at right
  have inputLeft : 1024*k+927 = 927+1024*k := by omega
  have inputRight : 1458*k+1321 = 1321+2*(729*k) := by omega
  rw [inputLeft, inputRight, left, right]
  omega

structure AscentRule where
  residue : Nat
  period : Nat
  depth : Nat
  power : Nat
  anchor : Nat
  base : Nat
  deriving DecidableEq

def AscentRule.valid (rule : AscentRule) : Prop :=
  0<rule.residue ∧ 0<rule.anchor ∧ 0<rule.base ∧
  rule.base < 2*rule.anchor-1 ∧ 2^rule.depth ≤ 2*3^rule.power ∧
  iterate rule.base rule.depth = 3*rule.anchor-1 ∧
  oddCount rule.base rule.depth = rule.power+1 ∧
  2^rule.period % 3^rule.power = 1 ∧
  2^(rule.residue-1) % 3^rule.power = rule.anchor

instance (rule : AscentRule) : Decidable rule.valid := by
  unfold AscentRule.valid
  infer_instance

theorem apply_ascent_rule (rule : AscentRule) (check : rule.valid) (q : Nat) :
    ∃ m, 0<m ∧ m<2^(rule.residue+rule.period*q)-1 ∧
      iterate m rule.depth = iterate (2^(rule.residue+rule.period*q)-1) 1 := by
  obtain ⟨rPos, anchorPos, basePos, lower, slope, endValue, odds, cycle, seed⟩ := check
  let d := 3^rule.power
  let e := (rule.residue-1)+rule.period*q
  let k := 2^e/d
  have cong : 2^e%d=rule.anchor := by
    dsimp [e]
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2^rule.period) q d, cycle]
    simpa [Nat.mod_mod, d] using seed
  have rep := Nat.mod_add_div (2^e) d
  rw [cong] at rep
  change rule.anchor+d*k=2^e at rep
  have exponent : rule.residue+rule.period*q = 1+e := by dsimp [e]; omega
  have target : 2^(rule.residue+rule.period*q)-1 = 2*(rule.anchor+d*k)-1 := by
    rw [exponent, Nat.pow_add, Nat.pow_one, rep]
  refine ⟨rule.base+2^rule.depth*k, by omega, ?_, ?_⟩
  · rw [target, Nat.mul_add]
    have hk := Nat.mul_le_mul_right k slope
    change 2^rule.depth*k ≤ (2*d)*k at hk
    rw [Nat.mul_assoc] at hk
    omega
  rw [target, iterate_two_pow_mul_sub_one (rule.anchor+d*k) 1 (by omega),
    iterate_add_pow_mul, endValue, odds, Nat.pow_succ]
  change 3*rule.anchor-1+(d*3)*k = 3*(rule.anchor+d*k)-1
  rw [Nat.mul_add, show d*3*k=3*(d*k) by ac_rfl]
  omega

def ascentRules : List AscentRule :=
  [⟨279, 486, 10, 6, 661, 927⟩,
   ⟨1389, 1458, 12, 7, 1111, 2079⟩,
   ⟨405, 1458, 12, 7, 607, 1135⟩,
   ⟨225, 1458, 12, 7, 2038, 3815⟩,
   ⟨1413, 1458, 12, 7, 904, 1691⟩]

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 4096 in
theorem ascent_rules_verified : ascentRules.all (fun rule => decide rule.valid) = true := by
  decide

theorem certified_ascent_rule (rule : AscentRule) (member : rule ∈ ascentRules) (q : Nat) :
    ∃ m, 0<m ∧ m<2^(rule.residue+rule.period*q)-1 ∧
      iterate m rule.depth = iterate (2^(rule.residue+rule.period*q)-1) 1 := by
  have checked := (List.all_eq_true.mp ascent_rules_verified) rule member
  exact apply_ascent_rule rule (of_decide_eq_true checked) q

theorem certified_ascent_rule_reaches_cycle (rule : AscentRule) (member : rule ∈ ascentRules)
    (q : Nat) (smallerReaches : ∀ m, 0<m → m<2^(rule.residue+rule.period*q)-1 →
      CollatzCoalescence.ReachesCycle m) :
    CollatzCoalescence.ReachesCycle (2^(rule.residue+rule.period*q)-1) := by
  obtain ⟨m, pos, less, collision⟩ := certified_ascent_rule rule member q
  exact CollatzCoalescence.reaches_cycle_of_merge _ m 1 rule.depth collision.symm
    (smallerReaches m pos less)

/-- The first new odd-Mersenne class from merging during the ascent. -/
theorem mersenne_279_mod_486 (q : Nat) :
    ∃ m, 0<m ∧ m<2^(279+486*q)-1 ∧
      iterate m 10 = iterate (2^(279+486*q)-1) 1 :=
  certified_ascent_rule ⟨279,486,10,6,661,927⟩ (by decide) q

end CollatzRewriteBarrier
