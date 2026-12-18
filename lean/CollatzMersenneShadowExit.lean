import CollatzMersenneHardLift
import CollatzMersenneHard
import CollatzMersenneShadowExitEntry
import CollatzMersenneRigidity

/-!
# A second variable-length prefix after leaving the negative cycle

On the valuation-one branch the post-shadow orbit may halve arbitrarily
many times before its next odd step. During that block the competing
orbit acquires additional odd steps, so the remaining exponent gap grows.
-/

namespace CollatzMersenneShadowExit

open CollatzDescent CollatzRunDescent CollatzMersenneHardLift
open CollatzMersenneHard (mersenne_crest_prefix normalize_nine)
open CollatzMersenneMerges (mersenne)

/-- An even block has no odd branches, independently of its quotient. -/
theorem oddCount_even_block (v t : Nat) : oddCount (2^t*v) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2^(t+1)*v=2*(2^t*v) by rw [Nat.pow_succ]; ac_rfl,
      oddCount_succ, Nat.mul_mod_right, if_pos rfl, step_two_mul, Nat.zero_add]
    exact ih

/-- Remove the whole halving block at once. Its companion lifts the
positive reference orbit from `10*3^d-1`. -/
theorem zero_reference_exit (d L v : Nat) :
    let q := 10+2^L*v
    let anchor := 10*3^d-1
    let e := oddCount anchor L
    iterate (q-10) L = v ∧
    iterate (3^d*q-1) L = iterate anchor L + 3^(d+e)*v ∧
    oddCount (q-10) L = 0 ∧ oddCount (3^d*q-1) L = e := by
  dsimp only
  have left : 10+2^L*v-10 = 2^L*v := by omega
  have right : 3^d*(10+2^L*v)-1 = (10*3^d-1)+2^L*(3^d*v) := by
    have anchorPos : 0 < 10*3^d :=
      Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [Nat.mul_add, Nat.mul_comm (3^d) 10,
      show 3^d*(2^L*v)=2^L*(3^d*v) by ac_rfl,
      Nat.sub_add_comm (show 1≤10*3^d by omega)]
  rw [left, right, iterate_two_pow_mul, iterate_add_pow_mul, oddCount_even_block,
    oddCount_add_pow_mul, Nat.pow_add]
  refine ⟨rfl, ?_, rfl, rfl⟩
  congr 1
  ac_rfl

/-- Even one clock near the zero reference increases the remaining
odd-count deficit. The full halving block cannot decrease it. -/
theorem zero_reference_gap_grows (d L : Nat) (time : 0<L) :
    d < d + oddCount (10*3^d-1) L := by
  have pos : 0 < (3:Nat)^d := Nat.pow_pos (by decide)
  have odd : (10*3^d-1)%2 = 1 := by omega
  obtain ⟨t, rfl⟩ : ∃ t, L=t+1 := ⟨L-1, by omega⟩
  rw [oddCount_succ, if_neg (by omega : (10*3^d-1)%2≠0)]
  omega

private theorem step_not_multiple_three_of_odd (n : Nat) (odd : n%2 ≠ 0) :
    step n % 3 ≠ 0 := by
  rw [step, if_neg odd]
  omega

private theorem iterate_preserves_nonmultiple_three (n t : Nat) (unit : n%3 ≠ 0) :
    iterate n t % 3 ≠ 0 := by
  induction t generalizing n with
  | zero => exact unit
  | succ t ih =>
    rw [iterate_succ]
    apply ih
    by_cases even : n%2=0
    · rw [step, if_pos even]
      omega
    · exact step_not_multiple_three_of_odd n even

/-- Once the reference for the competing orbit takes its first odd
branch, its endpoint remains a unit modulo three. This is the offset
needed for the next rational denominator-clearing block. -/
theorem zero_reference_offset_unit (d L : Nat) (time : 0<L) :
    iterate (10*3^d-1) L % 3 ≠ 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, L=t+1 := ⟨L-1, by omega⟩
  have pos : 0 < (3:Nat)^d := Nat.pow_pos (by decide)
  rw [iterate_succ]
  exact iterate_preserves_nonmultiple_three _ t
    (step_not_multiple_three_of_odd _ (by omega))

private theorem odd_three_pow (d : Nat) : (3:Nat)^d % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

/-- For each number k of completed three-step blocks and each extra even
run length w+1 (at least two), an entire even-parameter progression
has that exact run in the original orbit after it leaves the shadow. -/
theorem realize_zero_reference_exit (k w : Nat) (wPositive : 0<w) :
    ∃ m₀ < 2^(3*k+w+2), m₀%2=0 ∧ ∀ t,
      let m := m₀+2^(3*k+w+2)*t
      ∃ q u v,
        3^(2*3^m) = 9+64*q ∧
        (1+6*q)+1 = 2^(3*k+1)*u ∧ u%2=1 ∧
        3^(2*k+2)*(2*u) = 10+2^(w+1)*v ∧ v%2=1 := by
  let base := (2:Nat)^(3*k+1)
  let p := (2:Nat)^(w+1)
  let b := (3:Nat)^(2*k+2)
  let c := 5+2^w
  let inv := (3:Nat)^((p-1)*(2*k+2))
  let target := base*(c*inv%p)-1
  have pPos : 0<p := Nat.pow_pos (by decide)
  have basePos : 0<base := Nat.pow_pos (by decide)
  have pEven : p%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have baseEven : base%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
  have cOdd : c%2=1 := by
    dsimp [c]
    have even : (2:Nat)^w%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
    omega
  have invOdd : inv%2=1 := odd_three_pow _
  have targetUOdd : (c*inv%p)%2=1 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero pEven),
      Nat.mul_mod, cOdd, invOdd]
  have uPos : 0<c*inv%p := by omega
  have targetOdd : target%2=1 := by
    have multiple : (base*(c*inv%p))%2=0 := by rw [Nat.mul_mod, baseEven]; simp
    have hpos : 0<base*(c*inv%p) := Nat.mul_pos basePos uPos
    dsimp [target]
    omega
  have targetLt : target < base*p :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ pPos) basePos)
  have powerB : b*inv = (3^p)^(2*k+2) := by
    dsimp only [b, inv]
    rw [← Nat.pow_add, ← Nat.pow_mul]
    congr 1
    calc
      _ = 1*(2*k+2)+(p-1)*(2*k+2) := by rw [Nat.one_mul]
      _ = (1+(p-1))*(2*k+2) := by rw [Nat.add_mul]
      _ = _ := by rw [show 1+(p-1)=p by omega]
  have powerMod : (3^p)%p=1 := by
    obtain ⟨a, _, form⟩ := exact_power_period w
    change 3^p = 1+2^(w+3)*a at form
    rw [show w+3=(w+1)+2 by omega, Nat.pow_add, Nat.mul_assoc] at form
    change 3^p=1+p*(2^2*a) at form
    rw [form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact Nat.one_lt_two_pow (by omega)
  have product : (b*inv)%p=1 := by
    rw [powerB, Nat.pow_mod, powerMod, Nat.one_pow, Nat.mod_eq_of_lt]
    exact Nat.one_lt_two_pow (by omega)
  have width : 2^(3*k+w+1+1) = base*p := by
    dsimp [base, p]
    rw [← Nat.pow_add]
    congr 1
    omega
  obtain ⟨m₀, small, even, progression⟩ :=
    realize_even_crest_progression (3*k+w+1) target targetOdd
  have widths : 3*k+w+1+1=3*k+w+2 := by omega
  refine ⟨m₀, by simpa only [widths] using small, even, ?_⟩
  intro t
  dsimp only
  obtain ⟨q, crest, digits⟩ := progression t
  rw [width, Nat.mod_eq_of_lt targetLt] at digits
  let u := (c*inv)%p + p*((1+6*q)/(base*p))
  have evenEntry : (1+6*q)+1 = base*u := by
    have form := Nat.mod_add_div (1+6*q) (base*p)
    rw [digits] at form
    dsimp [target] at form
    dsimp only [u]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have uRes : u%p=(c*inv)%p := by
    dsimp [u]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have oddU : u%2=1 := by
    have rem := Nat.mod_mod_of_dvd u (Nat.dvd_of_mod_eq_zero pEven)
    rw [uRes, targetUOdd] at rem
    exact rem.symm
  have anchorRem : (b*u)%p=c%p := by
    rw [Nat.mul_mod b u p, uRes, ← Nat.mul_mod, Nat.mul_left_comm b c,
      Nat.mul_mod c (b*inv), product, Nat.mul_one, Nat.mod_mod]
  have splitU := Nat.mod_add_div (b*u) p
  rw [anchorRem] at splitU
  have splitC := Nat.mod_add_div c p
  have pForm : p = 2*2^w := by dsimp [p]; rw [Nat.pow_succ]; ac_rfl
  have cLe : c ≤ b*u := by
    by_cases lt : c<p
    · rw [Nat.mod_eq_of_lt lt] at splitU
      omega
    · have powEven : (2:Nat)^w%2=0 := Nat.two_pow_mod_two_eq_zero.mpr (by omega)
      have cBound : c≤9 := by dsimp [c] at lt ⊢; omega
      have baseLow : 9≤b := Nat.pow_le_pow_right (i := 2) (j := 2*k+2) (by decide : 0 < (3:Nat)) (by omega)
      have uPositive : 0<u := by omega
      exact Nat.le_trans cBound (Nat.le_trans baseLow (Nat.le_mul_of_pos_right b uPositive))
  let n := (b*u)/p-c/p
  have anchorForm : b*u = 5+2^w+p*n := by
    dsimp only [n]
    rw [Nat.mul_sub]
    have mulLe : p*(c/p) ≤ p*(b*u/p) :=
      Nat.mul_le_mul_left _ (Nat.div_le_div_right cLe)
    change b*u=c+(p*(b*u/p)-p*(c/p))
    omega
  have aForm : 3^(2*k+2)*(2*u) = 10+2^(w+1)*(1+2*n) := by
    change b*(2*u) = 10+p*(1+2*n)
    calc
      _ = 2*(b*u) := by ac_rfl
      _ = 2*(5+2^w)+p*(2*n) := by rw [anchorForm, Nat.mul_add]; congr 1; ac_rfl
      _ = _ := by rw [Nat.mul_add p, Nat.mul_one, pForm]; omega
  exact ⟨q,u,1+2*n,by simpa only [widths] using crest,evenEntry,oddU,aForm,by omega⟩


/-- An arbitrarily long exact halving block occurs at the second shadow
in genuine hard-family starts, with a deficit of at least k-2 throughout
the block, at independent clocks. -/
theorem hard_zero_reference_deficit (k w : Nat) (depth : 2≤k) (wPositive : 0<w) :
    ∃ m₀ < 2^(3*k+w+2), m₀%2=0 ∧ ∀ t,
      let m := m₀+2^(3*k+w+2)*t
      let s := 2*3^m
      let j := 5+3*k
      let L := w+1
      (iterate (mersenne (s+1)) (s+1+j+L))%2=1 ∧
      (∀ i ≤ L, oddCount (mersenne (s+1)) (s+1+j+i) = s+3+2*k) ∧
      (∀ i ≤ L, ∀ a, oddCount (mersenne (s+1)) (s+1+j+i)+(k-2) ≤
        oddCount (mersenne s) (s+j+a)) := by
  obtain ⟨m₀, small, even, progression⟩ :=
    realize_zero_reference_exit k w wPositive
  refine ⟨m₀, small, even, ?_⟩
  intro t
  dsimp only at *
  let s := 2*3^(m₀+2^(3*k+w+2)*t)
  let L := w+1
  obtain ⟨q, u, v, crest, entry, oddU, factor, oddV⟩ := progression t
  have uPos : 0<u := by omega
  change 3^s=9+64*q at crest
  obtain ⟨normalizeLo, normalizeHi, loOdds, hiOdds⟩ := normalize_nine s q crest
  have entryForm : 1+6*q = 2^(3*k+1)*u-1 := by omega
  obtain ⟨_, lowCount⟩ := CollatzMersenneShadowExitEntry.left_entry k 1 u uPos
  obtain ⟨upValue, upCount⟩ := CollatzMersenneShadowExitEntry.right_entry k 1 u depth uPos
  have upper : iterate (3^(s+1)-1) (5+3*k) = 2^L*v := by
    rw [iterate_add_steps, normalizeHi, entryForm, upValue]
    change 3^(2*k+2)*2*u-10 = 2^L*v
    rw [show 3^(2*k+2)*2*u = 3^(2*k+2)*(2*u) by ac_rfl, factor]
    simp [L]
  have totalUp : oddCount (mersenne (s+1)) (s+1+(5+3*k)) = s+3+2*k := by
    rw [(mersenne_crest_prefix (s+1) (5+3*k)).2, oddCount_add_steps,
      hiOdds, normalizeHi, entryForm, upCount]
    omega
  have totalLo : oddCount (mersenne s) (s+(5+3*k)) = s+1+3*k := by
    rw [(mersenne_crest_prefix s (5+3*k)).2, oddCount_add_steps,
      loOdds, normalizeLo, entryForm, lowCount]
    omega
  have atEntry : iterate (mersenne (s+1)) (s+1+(5+3*k)) = 2^L*v :=
    (mersenne_crest_prefix (s+1) (5+3*k)).1.trans upper
  have finalValue : iterate (mersenne (s+1)) (s+1+(5+3*k)+L) = v := by
    rw [iterate_add_steps _ (s+1+(5+3*k)) L, atEntry, iterate_two_pow_mul]
  have noOdds (i : Nat) (within : i≤L) :
      oddCount (mersenne (s+1)) (s+1+(5+3*k)+i) = s+3+2*k := by
    have power : 2^L*v = 2^i*(2^(L-i)*v) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le within]
    rw [oddCount_add_steps _ (s+1+(5+3*k)) i, totalUp, atEntry, power,
      oddCount_even_block, Nat.add_zero]
  change iterate (mersenne (s+1)) (s+1+(5+3*k)+L)%2=1 ∧ _
  refine ⟨finalValue ▸ oddV, noOdds, ?_⟩
  intro i within a
  change oddCount (mersenne (s+1)) (s+1+(5+3*k)+i)+(k-2) ≤
    oddCount (mersenne s) (s+(5+3*k)+a)
  rw [noOdds i within, oddCount_add_steps _ (s+(5+3*k)) a, totalLo]
  omega


/-- For a fixed first-shadow depth of at least three blocks, increasing
the second delay excludes any gap-one merger in its entire post-crest
window. This applies for all members whose crests exceed the scale bound. -/
theorem hard_zero_reference_no_early_merger
    (k w : Nat) (depth : 3≤k) (wPositive : 0<w) :
    ∃ m₀ < 2^(3*k+w+2), m₀%2=0 ∧ ∀ t,
      let m := m₀+2^(3*k+w+2)*t
      let s := 2*3^m
      let H := 5+3*k+(w+1)
      4^H < 3^(s+1) →
      ∀ i ≤ H, ∀ j ≤ H,
        iterate (mersenne (s+1)) (s+1+i) ≠ iterate (mersenne s) (s+j) := by
  obtain ⟨m₀, small, even, prog⟩ :=
    hard_zero_reference_deficit k w (by omega) wPositive
  refine ⟨m₀, small, even, ?_⟩
  intro t
  dsimp only
  let s := 2*3^(m₀+2^(3*k+w+2)*t)
  let j₀ := 5+3*k
  let H := j₀+(w+1)
  change 4^H < 3^(s+1) → ∀ i ≤ H, ∀ j ≤ H,
    iterate (mersenne (s+1)) (s+1+i) ≠ iterate (mersenne s) (s+j)
  intro large i hi j hj collision
  have atCrest : iterate (3^(s+1)-1) i = iterate (3^s-1) j := by
    rw [← (mersenne_crest_prefix (s+1) i).1, ← (mersenne_crest_prefix s j).1]
    exact collision
  have aligned := CollatzMersenneRigidity.bounded_collision_rigidity_above_four_power
      (s+1) s i j H hi hj large atCrest
  have align : i=j := aligned.1
  subst j
  let next := max j₀ i
  have nextWithin : next≤H := by
    have entryWithin : j₀≤H := by dsimp [H]; omega
    exact Nat.max_le.mpr ⟨entryWithin,hi⟩
  have advance : i+(next-i)=next := Nat.add_sub_of_le (Nat.le_max_right _ _)
  have nextMerge := congrArg (fun n => iterate n (next-i)) atCrest
  change iterate (iterate (3^(s+1)-1) i) (next-i) =
    iterate (iterate (3^s-1) i) (next-i) at nextMerge
  rw [← iterate_add_steps, ← iterate_add_steps, advance] at nextMerge
  have oddEqual := (CollatzMersenneRigidity.bounded_collision_rigidity_above_four_power
    (s+1) s next next H nextWithin nextWithin large nextMerge).2
  rw [← (mersenne_crest_prefix (s+1) next).2, ← (mersenne_crest_prefix s next).2] at oddEqual
  have nextSplit : j₀+(next-j₀)=next := Nat.add_sub_of_le (Nat.le_max_left _ _)
  obtain ⟨_, _, noDecrease⟩ := prog t
  have within : next-j₀≤w+1 := by dsimp [H] at nextWithin; omega
  have noDrop := noDecrease (next-j₀) within (next-j₀)
  change oddCount (mersenne (s+1)) (s+1+j₀+(next-j₀))+(k-2) ≤
    oddCount (mersenne s) (s+j₀+(next-j₀)) at noDrop
  have upTime : s+1+j₀+(next-j₀)=s+1+next := by omega
  have loTime : s+j₀+(next-j₀)=s+next := by omega
  rw [upTime, loTime, oddEqual] at noDrop
  omega

end CollatzMersenneShadowExit
