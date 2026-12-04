import CollatzMersenneRigidity
import CollatzMersenneHardLift

/-!
# An all-gap obstruction to bounded post-crest mergers

A signed coordinate with an odd denominator supplies two reference orbits
that differ at every synchronized clock. Affine lifting and bounded collision
rigidity transfer this separation to positive Mersenne crests with the same
low bits, for all shorter exponents and independently chosen suffix clocks.
-/

namespace CollatzMersenneRationalShadow

open CollatzDescent CollatzMersenneRigidity

/-- One Collatz step on the numerator of a number with odd denominator d. -/
private def next (d a : Int) : Int :=
  if a % 2 = 0 then a/2 else (3*a+d)/2

private def run (d a : Int) : Nat → Int
  | 0 => a
  | t+1 => run d (next d a) t

private def odds (d a : Int) : Nat → Nat
  | 0 => 0
  | t+1 => (if a%2=0 then 0 else 1) + odds d (next d a) t

private theorem branch_lift (d a q : Int) :
    next d (a+2*q) = next d a + (if a%2=0 then 1 else 3)*q := by
  unfold next
  rw [Int.add_mul_emod_self_left]
  split
  · rw [Int.add_mul_ediv_left _ _ (by decide), Int.one_mul]
  · rw [show 3*(a+2*q)+d = (3*a+d)+2*(3*q) by omega,
      Int.add_mul_ediv_left _ _ (by decide)]

private theorem run_lift (d a q : Int) (t : Nat) :
    run d (a+2^t*q) t = run d a t + 3^odds d a t*q ∧
    odds d (a+2^t*q) t = odds d a t := by
  induction t generalizing a q with
  | zero => simp [run, odds]
  | succ t ih =>
      have factor : a+2^(t+1)*q = a+2*(2^t*q) := by rw [Int.pow_succ]; ac_rfl
      rw [factor]
      simp only [run, odds, Int.add_mul_emod_self_left, branch_lift]
      let c : Int := if a%2=0 then 1 else 3
      have order : c*(2^t*q) = 2^t*(c*q) := by ac_rfl
      change (run d (next d a + c*(2^t*q)) t =
        run d (next d a) t + 3^((if a%2=0 then 0 else 1)+odds d (next d a) t)*q) ∧
        ((if a%2=0 then 0 else 1)+odds d (next d a + c*(2^t*q)) t =
          (if a%2=0 then 0 else 1)+odds d (next d a) t)
      rw [order]
      obtain ⟨p, e⟩ := ih (next d a) (c*q)
      rw [p, e, Int.pow_add]
      constructor
      · have scale : (3:Int)^(if a%2=0 then 0 else 1 : Nat) = c := by
          dsimp [c]
          split <;> decide
        rw [scale]
        congr 1
        ac_rfl
      · rfl

private theorem next_scaled (d a : Int) (hd : d%2=1) :
    next d (d*a) = d*next 1 a := by
  have parity : d*a%2 = a%2 := by rw [Int.mul_emod, hd]; simp
  unfold next
  rw [parity]
  split
  · rename_i even
    exact Int.mul_ediv_assoc _ (Int.dvd_iff_emod_eq_zero.mpr even)
  · rename_i odd
    have divided : (2:Int) ∣ (3*a+1) := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      omega
    rw [show 3*(d*a)+d = d*(3*a+1) by
      rw [Int.mul_add, Int.mul_one]; ac_rfl, Int.mul_ediv_assoc _ divided]

private theorem run_scaled (d a : Int) (hd : d%2=1) (t : Nat) :
    run d (d*a) t = d*run 1 a t ∧ odds d (d*a) t = odds 1 a t := by
  induction t generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
      have parity : d*a%2 = a%2 := by rw [Int.mul_emod, hd]; simp
      obtain ⟨p, e⟩ := ih (next 1 a)
      simp only [run, odds, next_scaled d a hd, parity, p, e, and_self]

private theorem run_of_nat (n t : Nat) :
    run 1 (n : Int) t = (iterate n t : Int) ∧ odds 1 (n : Int) t = oddCount n t := by
  induction t generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
      have parity : ((n : Int)%2=0) ↔ n%2=0 := by
        have cast := Int.natCast_emod n 2
        omega
      have nxt : next 1 (n : Int) = ↑(step n) := by
        unfold next step
        by_cases even : n%2=0
        · rw [if_pos (parity.mpr even), if_pos even, Int.natCast_ediv]
          rfl
        · rw [if_neg (fun h => even (parity.mp h)), if_neg even, Int.natCast_ediv]
          push_cast
          rfl
      obtain ⟨p, e⟩ := ih (step n)
      simp only [run, odds, nxt, iterate_succ, oddCount_succ, parity, p, e, and_self]

private theorem lower_region (d a : Int) (hd : 0 < d) (ha : -d ≤ a) (t : Nat) :
    -d ≤ run d a t := by
  induction t generalizing a with
  | zero => exact ha
  | succ t ih =>
      apply ih (next d a)
      unfold next
      split <;> omega

private theorem upper_reference (t : Nat) : run 1 (-38) t ≤ -5 := by
  have trap (n : Int) (h : n ∈ ([-38,-19,-28,-14,-7,-10,-5] : List Int)) :
      run 1 n t ≤ -5 := by
    induction t generalizing n with
    | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    | succ t ih =>
        apply ih (next 1 n)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact trap (-38) (by decide)

private theorem lower_reference (g t : Nat) (positive : 0 < g) :
    let d := (3:Int)^g
    run d (-37-d) t ≠ d*run 1 (-38) t := by
  dsimp only
  have upper := upper_reference t
  have rule (d : Int) (hd : 0<d) (h : -5*d < run d (-37-d) t) :
      run d (-37-d) t ≠ d*run 1 (-38) t := by
    have bound := Int.mul_le_mul_of_nonneg_left upper (by omega : 0≤d)
    omega
  by_cases large : 4 ≤ g
  · have hn : (3:Nat)^4 ≤ 3^g := Nat.pow_le_pow_right (by decide) large
    let d := (3:Int)^g
    have ample : 81 ≤ d := by
      have cast := Int.ofNat_le.mpr hn
      simpa only [Int.natCast_pow] using cast
    apply rule d (by omega)
    cases t with
    | zero => change -5*d < -37-d; omega
    | succ t =>
      have odd : d%2=1 := by
        have mod : (3:Nat)^g%2=1 := by rw [Nat.pow_mod]; simp
        have cast := Int.natCast_emod (3^g) 2
        rw [mod, Int.natCast_pow] at cast
        exact cast.symm
      have h : -d ≤ next d (-37-d) := by
        unfold next
        rw [if_pos (by omega : (-37-d)%2=0)]
        omega
      have stays := lower_region d _ (by omega : 0 < d) h t
      change -5*d < run d (next d (-37-d)) t
      omega
  · have casesG : g=1 ∨ g=2 ∨ g=3 := by omega
    rcases casesG with rfl | rfl | rfl
    · change run 3 (-40) t ≠ 3*run 1 (-38) t
      by_cases time : t < 5
      · have tc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases tc with rfl | rfl | rfl | rfl | rfl <;> decide
      · obtain ⟨u, rfl⟩ : ∃ u, t=u+5 := ⟨t-5, by omega⟩
        apply rule 3 (by decide)
        change -15 < run 3 (-3) u
        exact Int.lt_of_lt_of_le (by decide) (lower_region 3 _ (by decide) (by decide) u)
    · change run 9 (-46) t ≠ 9*run 1 (-38) t
      by_cases time : t < 5
      · have tc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
        rcases tc with rfl | rfl | rfl | rfl | rfl <;> decide
      · obtain ⟨u, rfl⟩ : ∃ u, t=u+5 := ⟨t-5, by omega⟩
        apply rule 9 (by decide)
        change -45 < run 9 (-9) u
        exact Int.lt_of_lt_of_le (by decide) (lower_region 9 _ (by decide) (by decide) u)
    · change run 27 (-64) t ≠ 27*run 1 (-38) t
      by_cases time : t < 2
      · have tc : t=0 ∨ t=1 := by omega
        rcases tc with rfl | rfl <;> decide
      · obtain ⟨u, rfl⟩ : ∃ u, t=u+2 := ⟨t-2, by omega⟩
        apply rule 27 (by decide)
        change -135 < run 27 (-16) u
        exact Int.lt_of_lt_of_le (by decide) (lower_region 27 _ (by decide) (by decide) u)

/-- A crest power congruent to -37 modulo 2^h avoids every lower
Mersenne crest within h accelerated steps on each clock, if r is large
enough for bounded collision rigidity. -/
theorem no_bounded_post_crest_merger (r m i j h q : Nat)
    (smaller : m < r) (hi : i≤h) (hj : j≤h) (large : 4^h<3^r)
    (resonance : 3^r+37 = 2^h*q) :
    iterate (3^r-1) i ≠ iterate (3^m-1) j := by
  intro collide
  obtain ⟨clock, counts⟩ := bounded_collision_rigidity_above_four_power
    r m i j h hi hj large collide
  subst j
  let g := r-m
  let d := (3:Int)^g
  let w := (2:Int)^(h-i)*q
  have rg : r = m+g := by dsimp [g]; omega
  have gpos : 0 < g := by dsimp [g]; omega
  have dp : d%2=1 := by
    have mod : (3:Nat)^g%2=1 := by rw [Nat.pow_mod]; simp
    have cast := Int.natCast_emod (3^g) 2
    rw [mod, Int.natCast_pow] at cast
    exact cast.symm
  have displacement : (3:Int)^r+37 = 2^i*w := by
    have cast := congrArg (fun n : Nat => (n : Int)) resonance
    push_cast at cast
    dsimp [w]
    rw [← Int.mul_assoc, ← Int.pow_add, Nat.add_sub_of_le hi]
    exact cast
  have cpow (e : Nat) : ((3^e-1 : Nat) : Int) = 3^e-1 := by
    push_cast [Int.natCast_sub (Nat.one_le_pow e 3 (by decide))]
    rfl
  have upper : d*((3^r-1 : Nat) : Int) = -38*d+2^i*(d*w) := by
    rw [cpow, show (3:Int)^r-1 = -38+2^i*w by omega, Int.mul_add]
    congr 1 <;> ac_rfl
  have lower : d*((3^m-1 : Nat) : Int) = -37-d+2^i*w := by
    rw [cpow, Int.mul_sub, Int.mul_one,
      show d*3^m = (3:Int)^r by rw [rg, Int.pow_add]; exact Int.mul_comm _ _]
    omega
  obtain ⟨hu, cu⟩ := run_lift d (-38*d) (d*w) i
  obtain ⟨hl, cl⟩ := run_lift d (-37-d) w i
  have ref : -38*d = d*(-38) := by ac_rfl
  obtain ⟨u, _⟩ := run_scaled d (-38) dp i
  rw [← ref] at u
  have upperActual := run_scaled d ((3^r-1 : Nat) : Int) dp i
  have lowerActual := run_scaled d ((3^m-1 : Nat) : Int) dp i
  obtain ⟨ua, uac⟩ := run_of_nat (3^r-1) i
  obtain ⟨la, lac⟩ := run_of_nat (3^m-1) i
  rw [← upper, upperActual.1, ua, u] at hu
  rw [← lower, lowerActual.1, la] at hl
  rw [← upper, upperActual.2, uac] at cu
  rw [← lower, lowerActual.2, lac] at cl
  have counts' : odds d (-37-d) i = g+odds d (-38*d) i := by
    rw [← cl, ← cu]
    omega
  have equalScale : (3:Int)^odds d (-37-d) i*w = 3^odds d (-38*d) i*(d*w) := by
    rw [counts', Int.pow_add]
    dsimp [d]
    ac_rfl
  rw [equalScale, ← collide] at hl
  apply lower_reference g i gpos
  change run d (-37-d) i = d*run 1 (-38) i
  have sides := hl.symm.trans hu
  omega

/-- There are arbitrarily large even parameters in the hard family that
evade all shorter Mersenne starts within any given post-crest window. -/
theorem no_uniform_hard_post_crest_horizon (h lower : Nat) :
    ∃ M > lower, M%2=0 ∧
      let r := CollatzMersenneHardLift.hardExponent M
      ∀ m < r, ∀ i ≤ h, ∀ j ≤ h,
        iterate (2^r-1) (r+i) ≠ iterate (2^m-1) (m+j) := by
  obtain ⟨M, gt, even, q, anchor⟩ :=
    CollatzMersenneHardLift.even_hard_negative_anchor h (lower+h)
  let r := CollatzMersenneHardLift.hardExponent M
  have expLarge : 2*h<r := by
    have hm : M < (3:Nat)^M := Nat.lt_pow_self (by decide)
    dsimp [r, CollatzMersenneHardLift.hardExponent]
    omega
  have large : (4:Nat)^h < 3^r := calc
    4^h ≤ 9^h := Nat.pow_le_pow_left (by decide) h
    _ = 3^(2*h) := by rw [Nat.pow_mul]
    _ < 3^r := (Nat.pow_lt_pow_iff_right (by decide)).mpr expLarge
  have resonance : 3^r+37 = 2^h*(64*q) := by
    change 3^r+37 = 2^(h+6)*q at anchor
    rw [anchor, Nat.pow_add, Nat.mul_assoc]
  refine ⟨M, by omega, even, ?_⟩
  dsimp only
  intro m smaller i hi j hj
  change iterate (2^r-1) (r+i) ≠ iterate (2^m-1) (m+j)
  have crest (s t : Nat) : iterate (2^s-1) (s+t) = iterate (3^s-1) t := by
    rw [CollatzRunDescent.iterate_add_steps]
    have exactCrest := CollatzRunDescent.iterate_two_pow_mul_sub_one 1 s (by decide)
    simpa using congrArg (fun n => iterate n t) exactCrest
  rw [crest r i, crest m j]
  exact no_bounded_post_crest_merger r m i j h _ smaller hi hj large resonance

end CollatzMersenneRationalShadow
