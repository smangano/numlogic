import CollatzCoalescence

/-!
# Every positive orbit meets a forward orbit from 511 modulo 512

Nine odd shortcuts send `512*q-1` to `19683*q-1`. A suitable number of
subsequent halvings gives any prescribed target prime to three. The finite
modular proof lifts one ternary digit at a time.
-/

namespace CollatzMersenneReentry

open CollatzDescent CollatzRunDescent CollatzCoalescence

/-- Given a solution modulo `m`, use one of three exponent increments
to solve the next ternary digit. Each finite certificate concerns just
three residues and three possible multipliers. -/
private theorem lift_digit (n m period : Nat) (positive : 0 < m)
    (certificate : ∀ d : Fin 3, ∃ e : Fin 3,
      (2^(period*e.val) * ((d.val+1)*m-1)) % (3*m) = 3*m-1)
    (previous : ∃ t < period, (2^t*n)%m = m-1) :
    ∃ t < 3*period, (2^t*n)%(3*m) = 3*m-1 := by
  obtain ⟨t, small, residue⟩ := previous
  let y := (2^t*n) % (3*m)
  have low : y%m = m-1 :=
    (Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left m 3)).trans residue
  have size : y < 3*m := Nat.mod_lt _ (by omega)
  let d : Fin 3 := ⟨y/m, (Nat.div_lt_iff_lt_mul positive).2 size⟩
  have form : (d.val+1)*m-1 = y := by
    have split := Nat.mod_add_div y m
    rw [low, Nat.mul_comm m (y/m)] at split
    change (y/m+1)*m-1 = y
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨e, matchDigit⟩ := certificate d
  refine ⟨period*e.val+t, ?_, ?_⟩
  · have bound := Nat.mul_le_mul_left period (show e.val ≤ 2 by omega)
    omega
  · rw [Nat.pow_add, Nat.mul_assoc, ← Nat.mul_mod_mod]
    rw [form] at matchDigit
    exact matchDigit

set_option exponentiation.threshold 15000 in
/-- Less than one full multiplicative period suffices for every target
coprime to three. The eight certificate checks are exact kernel reductions. -/
theorem padding_for_unit (n : Nat) (unit : n%3 ≠ 0) :
    ∃ t < 13122, (2^t*n)%19683 = 19682 := by
  have m3 : ∃ t < 2, (2^t*n)%3=2 := by
    by_cases h : n%3=2
    · exact ⟨0, by decide, by simpa using h⟩
    · exact ⟨1, by decide, by simp; omega⟩
  have m9 := lift_digit n 3 2 (by decide) (by decide) m3
  have m27 := lift_digit n 9 6 (by decide) (by decide) m9
  have m81 := lift_digit n 27 18 (by decide) (by decide) m27
  have m243 := lift_digit n 81 54 (by decide) (by decide) m81
  have m729 := lift_digit n 243 162 (by decide) (by decide) m243
  have m2187 := lift_digit n 729 486 (by decide) (by decide) m729
  have m6561 := lift_digit n 2187 1458 (by decide) (by decide) m2187
  exact lift_digit n 6561 4374 (by decide) (by decide) m6561

/-- The ancestor really takes nine odd shortcuts before halving down
to the specified unit. -/
theorem ancestor_511 (n : Nat) (unit : n%3 ≠ 0) :
    ∃ a t : Nat, a%512=511 ∧ t<13122 ∧
      oddCount a 9 = 9 ∧ iterate a 9 = 2^t*n ∧ iterate a (9+t) = n := by
  obtain ⟨t, small, residue⟩ := padding_for_unit n unit
  let q := (2^t*n)/19683+1
  have positive : 0 < q := Nat.zero_lt_succ _
  have form : 3^9*q-1 = 2^t*n := by
    have split := Nat.mod_add_div (2^t*n) 19683
    rw [residue] at split
    change 19683*((2^t*n)/19683+1)-1 = 2^t*n
    omega
  refine ⟨2^9*q-1, t, ?_, small, oddCount_two_pow_mul_sub_one q 9 positive,
    (iterate_two_pow_mul_sub_one q 9 positive).trans form,
    iterate_odd_then_even_of_factor q 9 t n positive form⟩
  change (512*q-1)%512=511
  omega

private theorem positive_padding (n modulus period : Nat) (ppos : 0 < period)
    (full : (2:Nat)^period%modulus=1)
    (previous : ∃ j < period, (2^j*n)%modulus=modulus-1) :
    ∃ t, 0<t ∧ t≤period ∧ (2^t*n)%modulus=modulus-1 := by
  obtain ⟨j, small, residue⟩ := previous
  by_cases hz : j=0
  · subst j
    refine ⟨period, ppos, Nat.le_refl _, ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul] at residue
    rw [Nat.mul_mod, full, Nat.one_mul, Nat.mod_mod, residue]
  · exact ⟨j, by omega, by omega, residue⟩

private theorem exact_shell (n t q : Nat) (tpos : 0<t) (positive : 0<q)
    (form : 3^9*q-1=2^t*n) :
    (2^9*q-1)%1024=511 ∧ (2^t*n)%2=0 := by
  have even : (2^t*n)%2=0 := by
    rw [Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr tpos]
    simp
  refine ⟨?_,even⟩
  change (512*q-1)%1024=511
  change 19683*q-1=2^t*n at form
  omega

set_option exponentiation.threshold 15000 in
/-- A strictly positive padding exponent can be chosen by replacing zero
with one full period. The new ancestor lies in the *exactly* nine-odd shell:
its first nine inputs are odd and the next input is even. -/
private theorem exact_nine_data (n : Nat) (unit : n%3 ≠ 0) :
    ∃ a t : Nat, a%1024=511 ∧ 0<t ∧ t≤13122 ∧
      oddCount a 9 = 9 ∧ (iterate a 9)%2=0 ∧ iterate a (9+t)=n ∧
      iterate a 9=2^t*n ∧ a≤2^t*n := by
  obtain ⟨t, tpos, bounded, congruent⟩ := positive_padding n 19683 13122
    (by decide) (by decide) (padding_for_unit n unit)
  let q := (2^t*n)/19683+1
  have positive : 0<q := Nat.zero_lt_succ _
  have form : 3^9*q-1 = 2^t*n := by
    have split := Nat.mod_add_div (2^t*n) 19683
    rw [congruent] at split
    change 19683*((2^t*n)/19683+1)-1 = 2^t*n
    omega
  obtain ⟨cls,even⟩ := exact_shell n t q tpos positive form
  have cliff := (iterate_two_pow_mul_sub_one q 9 positive).trans form
  refine ⟨2^9*q-1, t, cls, tpos, bounded, oddCount_two_pow_mul_sub_one q 9 positive,
    by rw [cliff, even], iterate_odd_then_even_of_factor q 9 t n positive form, cliff, ?_⟩
  rw [← form]
  change 512*q-1 ≤ 19683*q-1
  omega

/-- The exact-nine ancestor reaches the target in nine odd shortcuts and
a strictly positive, uniformly bounded number of halvings. -/
theorem exact_nine_ancestor (n : Nat) (unit : n%3 ≠ 0) :
    ∃ a t : Nat, a%1024=511 ∧ 0<t ∧ t≤13122 ∧
      oddCount a 9 = 9 ∧ (iterate a 9)%2=0 ∧ iterate a (9+t)=n := by
  obtain ⟨a,t,cls,pos,le,odds,even,joins,_,_⟩ := exact_nine_data n unit
  exact ⟨a,t,cls,pos,le,odds,even,joins⟩

set_option exponentiation.threshold 15000 in
/-- A nonconverging positive seed with binary valuation `h` has a
nonconverging exact-nine ancestor of a common forward value. The original
seed is determined by the three numbers `a,h,t`, with at most 13122
choices for `t`. Restricting `h < H` therefore bounds multiplicity by
`13122*H`, which is the finite part of the density transfer. -/
theorem bad_seed_transport (n h u : Nat) (split : n=2^h*u)
    (odd : u%2=1) (bad : ¬ReachesCycle n) :
    ∃ a t : Nat, a%1024=511 ∧ 0<t ∧ t≤13122 ∧ ¬ReachesCycle a ∧
      a < 2^13123*(n+1) ∧ iterate a (9+t)=iterate n (h+1) ∧
      n = 2^h*((2*(iterate a 9 / 2^t)-1)/3) := by
  let y := step u
  have relation : 3*u+1=2*y := by
    dsimp [y, step]
    rw [if_neg (by omega)]
    omega
  have unit : y%3≠0 := by omega
  have meets : iterate n (h+1) = y := by
    rw [split, iterate_add_steps, iterate_two_pow_mul]
    rfl
  obtain ⟨a,t,cls,pos,le,_,_,joins,cliff,size⟩ := exact_nine_data y unit
  have uLe : u≤n := by
    rw [split]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
  have scale : (2:Nat)^t≤2^13122 := Nat.pow_le_pow_right (by decide) le
  refine ⟨a,t,cls,pos,le,?_,?_,joins.trans meets.symm,?_⟩
  · intro good
    exact bad (reaches_cycle_of_merge n a (h+1) (9+t) (meets.trans joins.symm) good)
  · calc
      a ≤ 2^t*y := size
      _ ≤ 2^13122*(2*n) := Nat.mul_le_mul scale (by omega)
      _ = ((2:Nat)^13122*2)*n := (Nat.mul_assoc _ _ n).symm
      _ = 2^13123*n := congrArg (· * n) (Nat.pow_succ 2 13122).symm
      _ < 2^13123*(n+1) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  · rw [cliff, Nat.mul_div_cancel_left y (Nat.two_pow_pos t)]
    have recover : (2*y-1)/3=u := by omega
    rw [recover, ← split]

/-- Consecutive actual orbit segments: the source of each segment has
exactly nine initial odd shortcuts; all remaining steps up to its endpoint
are halvings. The last endpoint is the prescribed target. -/
def NineExcursions (target : Nat) : Nat → Nat → Prop
  | 0, a => a = target
  | k+1, a => ∃ t b, a%1024=511 ∧ 0<t ∧ t≤39366 ∧
      iterate a 9=2^t*b ∧ iterate a (9+t)=b ∧ NineExcursions target k b

private theorem odd_inside_511 (n i : Nat) (cls : n%512=511) (before : i<9) :
    iterate n i%2=1 := by
  have split := Nat.mod_add_div n 512
  rw [cls] at split
  have digits : ∀ j : Fin 9, iterate 511 j.val%2=1 := by decide
  have kept := prefix_parity_preserved 511 (n/512) 9 i before
  change iterate (511+512*(n/512)) i%2=iterate 511 i%2 at kept
  rw [split] at kept
  exact kept.trans (digits ⟨i,before⟩)

/-- No positive intermediate time in one certified excursion is another
511-class visit. In the first nine steps such a visit would force the
cliff to be odd. After that cliff the orbit keeps halving. -/
theorem no_interior_visit (a t b i : Nat) (tpos : 0<t) (ipos : 0<i)
    (before : i<9+t) (cliff : iterate a 9=2^t*b) : iterate a i%512≠511 := by
  intro cls
  have evenPow (e : Nat) (pos : 0<e) : (2^e*b)%2=0 := by
    rw [Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr pos]; simp
  by_cases early : i≤9
  · have diff : i+(9-i)=9 := by omega
    have odd := odd_inside_511 (iterate a i) (9-i) cls (by omega)
    rw [← iterate_add_steps, diff, cliff, evenPow t tpos] at odd
    contradiction
  · have htime : i=9+(i-9) := by omega
    have state : iterate a i = 2^(t-(i-9))*b := by
      conv => lhs; rw [htime, iterate_add_steps, cliff]
      exact iterate_two_pow_mul_prefix b t (i-9) (by omega)
    have even := evenPow (t-(i-9)) (by omega)
    have odd := odd_inside_511 (iterate a i) 0 cls (by decide)
    rw [iterate_zero, state, even] at odd
    contradiction

/-- The segment witnesses concatenate into one orbit, with the final
arrival time between ten and 39,375 shortcuts per segment. -/
theorem excursion_endpoint (n k a : Nat) (walk : NineExcursions n k a) :
    ∃ h, 10*k≤h ∧ h≤39375*k ∧ iterate a h=n := by
  induction k generalizing a with
  | zero => exact ⟨0, by simp, by simp, walk⟩
  | succ k ih =>
    obtain ⟨t,b,_,tpos,bound,_,joins,tail⟩ := walk
    obtain ⟨h,lo,hi,last⟩ := ih b tail
    exact ⟨9+t+h, by omega, by omega, by rw [iterate_add_steps, joins, last]⟩

set_option exponentiation.threshold 40000 in
/-- Any number of exact-nine excursions can precede the *same* unit
target on one positive orbit. The starting seed may vary with the length.
Lifting one additional ternary digit keeps each new ancestor prime to
three, so the construction can be repeated. -/
theorem prepend_excursions (n k : Nat) (unit : n%3 ≠ 0) :
    ∃ a, a%3 ≠ 0 ∧ NineExcursions n k a := by
  induction k with
  | zero => exact ⟨n, unit, rfl⟩
  | succ k ih =>
    obtain ⟨b,bunit,tail⟩ := ih
    have lifted := lift_digit b 19683 13122 (by decide) (by decide) (padding_for_unit b bunit)
    obtain ⟨t,tpos,bounded,residue⟩ := positive_padding b 59049 39366
      (by decide) (by decide) lifted
    let q := 3*((2^t*b)/59049+1)
    have pos : 0<q := by dsimp [q]; omega
    have form : 3^9*q-1=2^t*b := by
      have split := Nat.mod_add_div (2^t*b) 59049
      rw [residue] at split
      change 19683*(3*((2^t*b)/59049+1))-1=2^t*b
      omega
    obtain ⟨cls,_⟩ := exact_shell b t q tpos pos form
    refine ⟨2^9*q-1, ?_, t, b, cls, tpos, bounded,
      (iterate_two_pow_mul_sub_one q 9 pos).trans form,
      iterate_odd_then_even_of_factor q 9 t b pos form, tail⟩
    change (512*(3*((2^t*b)/59049+1))-1)%3 ≠ 0
    omega

/-- A positive orbit reaches a value prime to three. Initial even
steps shrink the seed, and an odd shortcut always ends prime to three. -/
private theorem reaches_unit (n : Nat) (positive : 0<n) :
    ∃ t, (iterate n t)%3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2=0
    · obtain ⟨t, unit⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨t+1, by simpa [iterate, step, even] using unit⟩
    · exact ⟨1, by simp [iterate, step, even]; omega⟩

/-- A universal convergence proof restricted to the all-odd nine-step
class is equivalent to the full positive-integer Collatz conjecture. -/
theorem all_511_iff_collatz :
    (∀ a : Nat, a%512=511 → ReachesCycle a) ↔
      ∀ n : Nat, 0<n → ReachesCycle n := by
  constructor
  · intro all n positive
    obtain ⟨j, unit⟩ := reaches_unit n positive
    obtain ⟨a,t,cls,_,_,_,joins⟩ := ancestor_511 (iterate n j) unit
    exact reaches_cycle_of_merge n a j (9+t) joins.symm (all a cls)
  · intro all a cls
    exact all a (by omega)

/-- Membership in a set of fast seeds already implies convergence.
If the set contains 1, forcing every orbit from the 511 class to visit
that set is exactly as strong as universal convergence. -/
theorem all_511_visit_iff_collatz (fast : Nat → Prop)
    (one : fast 1) (sound : ∀ n, fast n → ReachesCycle n) :
    (∀ a : Nat, a%512=511 → ∃ t, fast (iterate a t)) ↔
      ∀ n : Nat, 0<n → ReachesCycle n := by
  constructor
  · intro visits
    apply all_511_iff_collatz.mp
    intro a cls
    obtain ⟨t,hit⟩ := visits a cls
    exact reaches_cycle_of_merge a (iterate a t) t 0 rfl (sound _ hit)
  · intro all a cls
    obtain ⟨t,atOne | atTwo⟩ := all a (by omega)
    · exact ⟨t, atOne ▸ one⟩
    · refine ⟨t+1, ?_⟩
      rw [iterate_add_steps, atTwo, show iterate 2 1 = 1 by decide]
      exact one

/-- Even requiring that the orbit leave the all-odd shadow after exactly
nine shortcuts does not weaken the universal convergence assertion. -/
theorem exact_nine_iff_collatz :
    (∀ a : Nat, a%1024=511 → ReachesCycle a) ↔
      ∀ n : Nat, 0<n → ReachesCycle n := by
  constructor
  · intro all n positive
    obtain ⟨j, unit⟩ := reaches_unit n positive
    obtain ⟨a,t,cls,_,_,_,_,joins⟩ := exact_nine_ancestor (iterate n j) unit
    exact reaches_cycle_of_merge n a j (9+t) joins.symm (all a cls)
  · intro all a cls
    exact all a (by omega)

end CollatzMersenneReentry
