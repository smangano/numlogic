import CollatzMersenneObstacle
import CollatzMersenneMerges
import CollatzParityWords

namespace CollatzMersenneSecondary

open CollatzDescent CollatzRunDescent CollatzMersenneObstacle CollatzMersenneMerges

private theorem mod_complement (a d m : Nat) (hm : 0 < m) (hd : 0 < d)
    (small : d < m) (zero : (a+d) % m = 0) : a % m = m-d := by
  rw [Nat.add_mod a d m, Nat.mod_eq_of_lt small] at zero
  let b := a % m
  change (b+d) % m = 0 at zero
  have bound : b < m := Nat.mod_lt a hm
  have le := Nat.le_of_dvd (by omega : 0 < b+d) (Nat.dvd_of_mod_eq_zero zero)
  have lt : b+d-m < m := by omega
  rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt lt] at zero
  change b = m-d
  omega

private theorem subtract_factor (a b c : Nat) (ha : 0 < a) (hc : 0 < c)
    (exactFactor : a+(c-1) = b) : a-1 = b-c := by omega

private theorem clocks (r k : Nat) :
    r+67+k = (r+2+54)+(11+k) ∧ r+81+k = (r+67+k)+14 := by omega

private theorem gap_exponent (r : Nat) (large : 16 ≤ r) :
    17+(r-16) = r+1 := by omega

set_option maxRecDepth 8192 in
/-- The gap-sixteen comparison at the second normalization. The two
constants in the residue calculation are the smaller crest residue
modulo (2^{67}) and its corresponding quotient at the upper crest. -/
private theorem lower_crest (a z : Nat)
    (scale : 129140163 * a + 72057594037927935 = 147573952589676412928 * z) :
    iterate (a - 1) 67 = 3 ^ 7 * z - 1 := by
  let m := 147573952589676412928
  let inv := 131821474646527742699
  let p := 129140163
  let b := 77994451900195574507
  let q := a / m
  have prod : (p * a) % m = m - 72057594037927935 := by
    have hm := congrArg (fun x => x % m) scale
    change (p * a + 72057594037927935) % m = (m * z) % m at hm
    rw [Nat.mul_mod_right] at hm
    exact mod_complement _ _ _ (by decide) (by decide) (by decide) hm
  have inverse : (inv * p) % m = 1 := by decide
  have residue : a % m = b := calc
    _ = ((inv * p) * a) % m := by
      rw [Nat.mul_mod, inverse, Nat.one_mul, Nat.mod_mod]
    _ = (inv * (p*a)) % m := by rw [Nat.mul_assoc]
    _ = b := by rw [Nat.mul_mod, prod]; decide
  have split : a = b + m * q := by
    exact (residue ▸ Nat.mod_add_div a m).symm
  have quotient : z = 68251992 + p * q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m by decide)
    calc
      m*z = p*a + 72057594037927935 := scale.symm
      _ = (p*b + 72057594037927935) + m*(p*q) := by
        rw [split, Nat.mul_add, Nat.mul_left_comm p m q]
        ac_rfl
      _ = m*(68251992+p*q) := by
        rw [show p*b + 72057594037927935 = m*68251992 by decide, ← Nat.mul_add]
  have input : a - 1 = (b - 1) + 2 ^ 67 * q := by
    rw [split]
    change b + m*q - 1 = b - 1 + m*q
    have pos : 0 < b := by decide
    clear scale prod inverse residue split quotient
    omega
  have endpoint : iterate (b - 1) 67 = 149267106503 := by decide
  have odds : oddCount (b - 1) 67 = 24 := by decide
  rw [input, iterate_add_pow_mul, endpoint, odds, quotient, Nat.mul_add]
  rw [← Nat.mul_assoc, show (3:Nat)^7*p = 3^24 by decide,
    show (3:Nat)^7*68251992 = 149267106504 by decide]
  clear scale prod inverse residue split quotient input
  omega

/-- The gap-sixteen pair after stripping the first two forced runs in
the exact valuation-54 shell. -/
theorem shell_fifty_four_shifted_pair (r k p : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3 ^ (r+1) + 72057594037927935 = 2 ^ (67+k) * p) :
    iterate (mersenne r) (r+67+k) = 3 ^ (11+k) * p - 1 ∧
      iterate (mersenne (r-16)) (r-16+67+k) = 3 ^ (7+k) * p - 1 := by
  let z := 2 ^ k * p
  let q := 2 ^ 11 * z - 1
  have factor' : 3 ^ (r+1) + 72057594037927935 = 2 ^ 67 * z := by
    rw [Nat.pow_add 2 67 k, Nat.mul_assoc] at factor
    exact factor
  have normalized : 3 ^ (r+1) - 1 = 2 ^ (54+2) * q := by
    change 3 ^ (r+1) - 1 = 72057594037927936 * (2048 * z - 1)
    rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc, Nat.mul_one]
    exact subtract_factor _ _ _ (Nat.pow_pos (by decide)) (by decide) factor'
  have upper' := normalized_odd_mersenne r 54 q odd normalized
  have upper : iterate (mersenne r) (r+67+k) = 3 ^ (11+k) * p - 1 := by
    unfold mersenne
    rw [(clocks r k).1, iterate_add_steps, upper']
    change iterate (2 ^ 11 * (2 ^ k * p) - 1) (11+k) = _
    rw [← Nat.mul_assoc, ← Nat.pow_add, iterate_two_pow_mul_sub_one _ _ positive]
  have crest : iterate (mersenne (r-16)) (r-16) = 3 ^ (r-16) - 1 := by
    simpa [mersenne] using iterate_two_pow_mul_sub_one 1 (r-16) (by decide)
  have scale : 129140163 * 3 ^ (r-16) + 72057594037927935 =
      147573952589676412928 * z := by
    rw [← gap_exponent r large, Nat.pow_add] at factor'
    exact factor'
  have lower : iterate (mersenne (r-16)) (r-16+67+k) = 3 ^ (7+k) * p - 1 := by
    rw [iterate_add_steps, iterate_add_steps, crest, lower_crest _ _ scale]
    change iterate (3 ^ 7 * (2 ^ k * p) - 1) k = _
    have product : 3 ^ 7 * (2 ^ k * p) = 2 ^ k * (3 ^ 7 * p) := by ac_rfl
    rw [product, iterate_two_pow_mul_sub_one _ _ (Nat.mul_pos (by decide) positive),
      ← Nat.mul_assoc, ← Nat.pow_add]
    rw [Nat.add_comm k 7]
  exact ⟨upper, lower⟩

/-- The gap-sixteen comparison merges if the shifted smaller crest
has a certified residue modulo `2^14`. -/
theorem shell_fifty_four_merger_of_mem (r k p : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3 ^ (r+1) + 72057594037927935 = 2 ^ (67+k) * p)
    (residue : (3 ^ (7+k) * p) % 2 ^ 14 ∈ gapFourCrestResidues) :
    iterate (mersenne r) (r+81+k) =
      iterate (mersenne (r-16)) (r-16+81+k) := by
  obtain ⟨upper, lower⟩ := shell_fifty_four_shifted_pair r k p odd large positive factor
  have lead : 3 ^ (11+k) * p = 81 * (3 ^ (7+k) * p) := by
    rw [show 11+k = 4+(7+k) from Nat.add_assoc 4 7 k, Nat.pow_add 3 4 (7+k), Nat.mul_assoc]
  have split := Nat.mod_add_div (3 ^ (7+k) * p) (2 ^ 14)
  rw [(clocks r k).2, (clocks (r-16) k).2,
    iterate_add_steps (mersenne r) (r+67+k) 14,
    iterate_add_steps (mersenne (r-16)) (r-16+67+k) 14, upper, lower, lead, ← split]
  exact gap_four_crest_merger_of_mem _ _ residue

theorem shell_fifty_four_merger (r k p : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3 ^ (r+1) + 72057594037927935 = 2 ^ (67+k) * p)
    (residue : (3 ^ (7+k) * p) % 2 ^ 14 = 14395) :
    iterate (mersenne r) (r+81+k) =
      iterate (mersenne (r-16)) (r-16+81+k) := by
  apply shell_fifty_four_merger_of_mem r k p odd large positive factor
  rw [residue]
  decide

private def nestedFiftyFourRule : MergeRule :=
  ⟨1577581844194465021217549980230515307028453829063164073494300605564296626175,
    2^253, 16, 255,
    34525447387243330701290072993241132477270816791208395214661941851892583928555⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem nested_fifty_four_rule_valid : valid nestedFiftyFourRule := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · rw [← powerMod_eq]
    decide +kernel
  · rw [← powerMod_eq]
    decide +kernel

/-- A nested gap-sixteen reduction outside the previous fourteen-step
table. The period is certified using only modular powers. -/
theorem nested_fifty_four_progression (q : Nat) :
    let r := 1577581844194465021217549980230515307028453829063164073494300605564296626175
      + 2^253*q
    iterate (mersenne r) (r+255) =
      iterate (mersenne (r-16)) (r-16+255) :=
  apply_rule nestedFiftyFourRule nested_fifty_four_rule_valid q

private theorem lower_after_fifteen (a w : Nat) (scale : 81*a = 32768*w+1) :
    iterate (a-1) 15 = 9*w+1 := by
  let q := a / 32768
  have product : (81*a) % 32768 = 1 := by
    rw [scale, Nat.add_comm, Nat.add_mul_mod_self_left]
  have residue : a % 32768 = 18609 := calc
    _ = ((18609*81)*a) % 32768 := by
      rw [Nat.mul_mod, show (18609*81)%32768 = 1 by decide, Nat.one_mul, Nat.mod_mod]
    _ = (18609*(81*a)) % 32768 := by rw [Nat.mul_assoc]
    _ = _ := by rw [Nat.mul_mod, product]
  have split : a = 18609+32768*q := (residue ▸ Nat.mod_add_div a 32768).symm
  have quotient : w = 46 + 81*q := by
    rw [split, Nat.mul_add, Nat.mul_left_comm 81 32768 q] at scale
    omega
  have input : a-1 = 18608+2^15*q := by rw [split]; omega
  rw [input, iterate_add_pow_mul, quotient,
    show iterate 18608 15 = 415 by decide,
    show oddCount 18608 15 = 6 by decide, Nat.mul_add]
  omega

private theorem expanding_quarter (w : Nat)
    (branch : w % 2048 = 767 ∨ w % 4096 = 511) :
    ∃ z i, (i = 10 ∨ i = 11) ∧ w = 4*z+3 ∧
      iterate w i = iterate (9*z+8) (i-2) ∧
      iterate (9*w+1) i = iterate z (i-2) := by
  rcases branch with eleven | twelve
  · let q := w/2048
    have split : w = 767+2048*q := (eleven ▸ Nat.mod_add_div w 2048).symm
    rw [split]
    have quarter := CollatzParityWords.eleven_step_quarter_comparison q
    exact ⟨191+512*q, 10, Or.inl rfl, by omega, quarter.1, quarter.2.1⟩
  · let q := w/4096
    have split : w = 511+4096*q := (twelve ▸ Nat.mod_add_div w 4096).symm
    rw [split]
    have quarter := CollatzParityWords.twelve_step_quarter_comparison q
    exact ⟨127+1024*q, 11, Or.inr rfl, by omega, quarter.1, quarter.2.1⟩

private theorem quarter_ternary_residue (z p : Nat)
    (halving : 3^11*p = 1+2^15*(4*z+3)) : z % 243 = 193 := by
  have scale : 177147*p = 131072*z+98305 := by
    calc
      _ = 1+32768*(4*z+3) := halving
      _ = 1+(131072*z+98304) := by rw [Nat.mul_add, ← Nat.mul_assoc]
      _ = _ := by rw [Nat.add_left_comm]
  have multiple : 243*(80190*p) = 243*(59333*z+44500)+(z+50) := calc
    _ = 110*(177147*p) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    _ = 110*(131072*z+98305) := congrArg (110*·) scale
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]; omega
  have residue := congrArg (· % 243) multiple
  dsimp only at residue
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at residue
  exact mod_complement z 50 243 (by decide) (by decide) (by decide) residue.symm

/-- Both growing return classes admit a second decreasing comparison
using the ternary constraint supplied by the shell. The new lower
coordinate has exact three-adic valuation two. -/
theorem expanding_offset_eleven_comparison (w p : Nat)
    (halving : 3^11*p = 1+2^15*w)
    (branch : w % 2048 = 767 ∨ w % 4096 = 511) :
    ∃ u i, (i = 10 ∨ i = 11) ∧ 9*u+11 = 2*w ∧ u % 27 = 9 ∧
      iterate w i = iterate (9*u+11) (i+1) ∧
      iterate (9*w+1) i = iterate u (i+1) := by
  obtain ⟨z, i, clock, wForm, left, right⟩ := expanding_quarter w branch
  have residue : z % 243 = 193 := quarter_ternary_residue z p (by rwa [wForm] at halving)
  obtain ⟨q, split⟩ : ∃ q, z = 193+243*q :=
    ⟨z/243, (residue ▸ Nat.mod_add_div z 243).symm⟩
  clear residue halving branch
  let u := 171+216*q
  have lowerForm : z = 4+9*(21+27*q) := by rw [split]; omega
  have smallForm : u = 3+8*(21+27*q) := by dsimp [u]; omega
  have comparison := CollatzParityWords.offset_eight_to_eleven_comparison (21+27*q)
  dsimp only at comparison
  rw [← lowerForm, ← smallForm] at comparison
  have time : i+1 = 3+(i-2) := by omega
  refine ⟨u, i, clock, ?_, ?_, ?_, ?_⟩
  · rw [wForm, split]
    dsimp [u]
    omega
  · dsimp [u]
    rw [Nat.add_mod, Nat.mul_mod, show 216 % 27 = 0 by decide, Nat.zero_mul]
  · rw [left, time, iterate_add_steps, comparison.2.1]
  · rw [right, time, iterate_add_steps, comparison.1]

private theorem shell_fifty_four_normalized_pair (r p w : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3^(r+1)+72057594037927935 = 2^67*p)
    (halving : 3^11*p = 1+2^15*w) :
    iterate (mersenne r) (r+82) = w ∧
      iterate (mersenne (r-16)) (r-16+82) = 9*w+1 := by
  have factor' : 3^(r+1)+72057594037927935 = 2^(67+0)*p := factor
  obtain ⟨upper, lower⟩ := shell_fifty_four_shifted_pair r 0 p odd large positive factor'
  change iterate (mersenne r) (r+67) = 3^11*p-1 at upper
  change iterate (mersenne (r-16)) (r-16+67) = 3^7*p-1 at lower
  have highForm : 3^11*p-1 = 2^15*w := by rw [halving, Nat.add_sub_cancel_left]
  have scale : 81*(3^7*p) = 32768*w+1 := calc
    _ = 3^11*p := by rw [← Nat.mul_assoc]
    _ = _ := halving.trans (Nat.add_comm _ _)
  constructor
  · calc
      _ = iterate (iterate (mersenne r) (r+67)) 15 := iterate_add_steps _ (r+67) 15
      _ = iterate (2^15*w) 15 := congrArg (iterate · 15) (upper.trans highForm)
      _ = w := iterate_two_pow_mul w 15
  · calc
      _ = iterate (iterate (mersenne (r-16)) (r-16+67)) 15 :=
        iterate_add_steps _ (r-16+67) 15
      _ = iterate (3^7*p-1) 15 := congrArg (iterate · 15) lower
      _ = 9*w+1 := lower_after_fifteen _ _ scale

/-- The offset-eleven comparison applies to the original two
Mersenne trajectories with their exponent-adjusted clocks. -/
theorem shell_fifty_four_compressed_pair (r p w : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3^(r+1)+72057594037927935 = 2^67*p)
    (halving : 3^11*p = 1+2^15*w)
    (branch : w % 2048 = 767 ∨ w % 4096 = 511) :
    ∃ u i, (i = 10 ∨ i = 11) ∧ 9*u+11 = 2*w ∧ u % 27 = 9 ∧
      iterate (mersenne r) (r+82+i) = iterate (9*u+11) (i+1) ∧
      iterate (mersenne (r-16)) (r-16+82+i) = iterate u (i+1) := by
  obtain ⟨u, i, clock, high, ternary, left, right⟩ :=
    expanding_offset_eleven_comparison w p halving branch
  obtain ⟨upper, lower⟩ := shell_fifty_four_normalized_pair r p w odd large positive factor halving
  exact ⟨u, i, clock, high, ternary,
    by rw [iterate_add_steps, upper, left], by rw [iterate_add_steps, lower, right]⟩

private theorem follow_normalized_pair (r w a b i t : Nat)
    (upper : iterate (mersenne r) (r+82) = w)
    (lower : iterate (mersenne (r-16)) (r-16+82) = 9*w+1)
    (prelude : iterate w i = a ∧ iterate (9*w+1) i = b) :
    iterate (mersenne r) ((r+82)+(i+t)) = iterate a t ∧
      iterate (mersenne (r-16)) ((r-16+82)+(i+t)) = iterate b t := by
  rw [iterate_add_steps _ (r+82), iterate_add_steps _ (r-16+82), upper, lower,
    iterate_add_steps w i, iterate_add_steps (9*w+1) i, prelude.1, prelude.2]
  exact ⟨rfl, rfl⟩

/-- Both expanding roots have refinements that enter the decreasing
induction. The two trajectories first agree at the stated clock once
their initial Mersenne ascents have been aligned. -/
theorem shell_fifty_four_inductive_merger (r p w v i k : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3^(r+1)+72057594037927935 = 2^67*p)
    (halving : 3^11*p = 1+2^15*w)
    (branch : ∃ q, (i = 18 ∧ w = 166655+2^18*q ∧ v = 37540+59049*q) ∨
      (i = 19 ∧ w = 111103+2^19*q ∧ v = 37540+177147*q))
    (residue : (55*v) % (32*64^k) = 1+16*64^k) :
    iterate (mersenne r) ((r+82)+(i+(6*k+5))) =
      iterate (mersenne (r-16)) ((r-16+82)+(i+(6*k+5))) ∧
    iterate (mersenne r) ((r+82)+(i+(6*k+4))) ≠
      iterate (mersenne (r-16)) ((r-16+82)+(i+(6*k+4))) := by
  have prelude : iterate w i = v ∧ iterate (9*w+1) i = 9*v+1 := by
    obtain ⟨q, left | right⟩ := branch
    · rw [left.1, left.2.1, left.2.2]
      have result := CollatzParityWords.eleven_step_contracting_prelude q
      exact ⟨result.1, result.2.1⟩
    · rw [right.1, right.2.1, right.2.2]
      have result := CollatzParityWords.twelve_step_contracting_prelude q
      exact ⟨result.1, result.2.1⟩
  obtain ⟨upper, lower⟩ := shell_fifty_four_normalized_pair r p w odd large positive factor halving
  have endpoints (t : Nat) := follow_normalized_pair r w v (9*v+1) i t upper lower prelude
  have exit := CollatzParityWords.contracting_exit_of_residue v k residue
  exact ⟨by rw [(endpoints (6*k+5)).1, (endpoints (6*k+5)).2]; exact exit.1,
    by rw [(endpoints (6*k+4)).1, (endpoints (6*k+4)).2]; exact exit.2⟩

/-- The odd-run merger applies after either expanding return on all
lengths of the subsequent odd run. -/
theorem shell_fifty_four_odd_run_merger (r p w i k h : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3^(r+1)+72057594037927935 = 2^67*p)
    (halving : 3^11*p = 1+2^15*w) (cofactorPositive : 0 < h)
    (branch : ∃ q, (i = 11 ∧ w = 767+2048*q ∧ 2^(k+3)*h-1 = 820+2187*q) ∨
      (i = 12 ∧ w = 511+4096*q ∧ 2^(k+3)*h-1 = 820+6561*q))
    (residue : (3^(k+2)*h)%4 = 3) :
    iterate (mersenne r) ((r+82)+(i+(k+5))) =
      iterate (mersenne (r-16)) ((r-16+82)+(i+(k+5))) := by
  let b := 2^(k+3)*h-1
  have prelude : iterate w i = 9*b+1 ∧ iterate (9*w+1) i = b := by
    obtain ⟨q, left | right⟩ := branch
    · rw [left.1, left.2.1, show b = 820+2187*q from left.2.2]
      have result := CollatzParityWords.eleven_step_expanding_return q
      exact ⟨result.1, result.2.1⟩
    · rw [right.1, right.2.1, show b = 820+6561*q from right.2.2]
      have result := CollatzParityWords.twelve_step_expanding_return q
      exact ⟨result.1, result.2.1⟩
  obtain ⟨upper, lower⟩ := shell_fifty_four_normalized_pair r p w odd large positive factor halving
  have endpoints := follow_normalized_pair r w (9*b+1) b i (k+5) upper lower prelude
  rw [endpoints.1, endpoints.2]
  exact (CollatzParityWords.odd_run_merge k h cofactorPositive residue).symm

/-- The alternate four-step odd-run refinement enters one of the
offset-two inductions. The first merger is after the indicated number
of seven- or eight-step blocks. -/
theorem shell_fifty_four_offset_two_merger (r p w d i s k : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3^(r+1)+72057594037927935 = 2^67*p)
    (halving : 3^11*p = 1+2^15*w)
    (branch : ∃ q, (i = 17 ∧ w = 35583+2^18*q ∧ d = 16031+118098*q) ∨
      (i = 18 ∧ w = 373247+2^19*q ∧ d = 252227+354294*q))
    (residue : (s = 7 ∧ (101*d)%(128^(k+1)) = 7+64*128^k) ∨
      (s = 8 ∧ (175*d)%(256^(k+1)) = 53+128*256^k)) :
    iterate (mersenne r) ((r+82)+(i+(s*k+s))) =
      iterate (mersenne (r-16)) ((r-16+82)+(i+(s*k+s))) ∧
    iterate (mersenne r) ((r+82)+(i+(s*k+(s-1)))) ≠
      iterate (mersenne (r-16)) ((r-16+82)+(i+(s*k+(s-1)))) := by
  have prelude : iterate w i = d ∧ iterate (9*w+1) i = 9*d+2 := by
    obtain ⟨q, left | right⟩ := branch
    · rw [left.1, left.2.1, left.2.2]
      have result := CollatzParityWords.eleven_step_offset_two_prelude q
      exact ⟨result.1, result.2.1⟩
    · rw [right.1, right.2.1, right.2.2]
      have result := CollatzParityWords.twelve_step_offset_two_prelude q
      exact ⟨result.1, result.2.1⟩
  have exit : iterate d (s*k+s) = iterate (9*d+2) (s*k+s) ∧
      iterate d (s*k+(s-1)) ≠ iterate (9*d+2) (s*k+(s-1)) := by
    rcases residue with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact CollatzParityWords.offset_two_seven_return_induction d k h
    · exact CollatzParityWords.offset_two_eight_return_induction d k h
  obtain ⟨upper, lower⟩ := shell_fifty_four_normalized_pair r p w odd large positive factor halving
  have endpoints (t : Nat) := follow_normalized_pair r w d (9*d+2) i t upper lower prelude
  exact ⟨by rw [(endpoints (s*k+s)).1, (endpoints (s*k+s)).2]; exact exit.1,
    by rw [(endpoints (s*k+(s-1))).1, (endpoints (s*k+(s-1))).2]; exact exit.2⟩

private theorem expanding_clock (x k : Nat) :
    x+87+11*k = (x+82)+(11*k+5) := by omega

/-- On the exact 54, 11, 15 valuation subfamily, any number of
eleven-step expanding returns followed by the exit word still gives a
merger with the exponent-sixteen-smaller Mersenne start. -/
theorem shell_fifty_four_expanding_exit (r p w k : Nat)
    (odd : r % 2 = 1) (large : 16 ≤ r) (positive : 0 < p)
    (factor : 3 ^ (r+1) + 72057594037927935 = 2 ^ 67 * p)
    (halving : 3 ^ 11 * p = 1 + 2 ^ 15 * w)
    (residue : (2187^k*(139*w+1931)) % (32*2048^k) = 8*2048^k) :
    iterate (mersenne r) (r+87+11*k) =
      iterate (mersenne (r-16)) (r-16+87+11*k) := by
  obtain ⟨returns, exit⟩ := CollatzParityWords.expanding_exit_of_residue w k residue
  obtain ⟨upper, lower⟩ := shell_fifty_four_normalized_pair r p w odd large positive factor halving
  rw [expanding_clock r k, expanding_clock (r-16) k,
    iterate_add_steps (mersenne r) (r+82),
    iterate_add_steps (mersenne (r-16)) (r-16+82), upper, lower]
  exact CollatzParityWords.expanding_returns_then_exit w k returns exit

end CollatzMersenneSecondary
