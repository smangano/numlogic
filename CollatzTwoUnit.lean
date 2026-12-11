import CollatzDyadicGuard

/-!
# Bounded changes preserving the binary parity split

A parity-compatible map at bounded distance from the shortcut map has
a periodic signed error. At distance at most two, exact halving and
the step at 1 leave only five possible maps. Cycles eliminate three.
The result gives necessary conditions, with no convergence assumption
on the two surviving formulas.
-/

namespace CollatzTwoUnit

open CollatzDescent CollatzDyadicGuard

/-- One extra input bit shifts the next output bit. -/
def Lift (f : Nat → Nat) : Prop :=
  ∀ n k q : Nat, f (n + 2^(k+1)*q) % 2^(k+1) = (f n + 2^k*q) % 2^(k+1)

/-- The original binary requirement, stated for the parity at each time.
Preservation of all earlier parities follows by applying the requirement
an even number of times at an earlier position. -/
def Flip (f : Nat → Nat) : Prop :=
  ∀ n t : Nat, run f (n + 2^t) t % 2 = (run f n t + 1) % 2

def Near (f : Nat → Nat) (B : Nat) : Prop :=
  ∀ n, f n ≤ step n + B ∧ step n ≤ f n + B

/-- The remaining nontrivial candidate. -/
def neighbor (n : Nat) : Nat :=
  if n % 4 = 3 then step n + 2 else step n

theorem step_lift : Lift step := by
  intro n k q
  rw [Nat.pow_succ', Nat.mul_assoc, step_add_two_mul]
  unfold stepScale
  split
  · rw [Nat.one_mul]
  · have h : step n + 3 * (2^k*q) = step n + 2^k*q + (2 * 2^k)*q := by
      rw [Nat.mul_assoc 2]
      omega
    rw [h, Nat.add_mul_mod_self_left]

theorem neighbor_lift : Lift neighbor := by
  intro n k q
  cases k with
  | zero =>
    have same (x : Nat) : neighbor x % 2 = step x % 2 := by
      unfold neighbor
      split <;> omega
    rw [same, step_lift n 0 q]
    exact Nat.add_mod_eq_add_mod_right _ (same _).symm
  | succ k =>
    have low : (n + 2^(k+2)*q) % 4 = n % 4 := by
      have d : 4 ∣ 2^(k+2) := Nat.pow_dvd_pow 2 (show 2 ≤ k+2 by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd d q),
        Nat.add_zero, Nat.mod_mod]
    unfold neighbor
    rw [low]
    split
    · rw [Nat.add_right_comm (step n)]
      exact Nat.add_mod_eq_add_mod_right _ (step_lift _ _ _)
    · exact step_lift _ _ _

theorem neighbor_spec :
    Near neighbor 2 ∧ (∀ n, neighbor (2*n) = n) ∧ neighbor 1 = 2 ∧ neighbor ≠ step := by
  refine ⟨fun n => ?_, fun n => ?_, rfl, fun eq => ?_⟩
  · unfold neighbor
    split <;> omega
  · simp [neighbor, step, show (2*n)%4 ≠ 3 by omega]
  · have h := congrFun eq 3
    exact absurd h (by decide)

/-- Add B to the signed discrepancy to keep all arithmetic in Nat. -/
def error (f : Nat → Nat) (B n : Nat) := f n + B - step n

variable {f : Nat → Nat} {B : Nat}

theorem flip_mul (flip : Flip f) (n i q : Nat) :
    run f (n + 2^i*q) i % 2 = (run f n i + q) % 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, flip, ← Nat.add_assoc]
    exact Nat.add_mod_eq_add_mod_right _ ih

theorem preserves (flip : Flip f) (n t i : Nat) (lt : i < t) :
    run f (n + 2^t) i % 2 = run f n i % 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ t by omega)
  rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, flip_mul flip, Nat.add_mul_mod_self_left]

/-- Matching the first k parities recovers the first k input bits. -/
theorem parity_injective (flip : Flip f) (x y k : Nat)
    (same : ∀ i < k, run f x i % 2 = run f y i % 2) :
    x % 2^k = y % 2^k := by
  induction k with
  | zero => rw [Nat.pow_zero]; omega
  | succ k ih =>
    have low := ih (fun i hi => same i (by omega))
    have split (n : Nat) :
        run f n k % 2 = (run f (n % 2^k) k + n / 2^k) % 2 := by
      simpa only [Nat.mod_add_div] using flip_mul flip (n%2^k) k (n/2^k)
    have agree := same k (by omega)
    rw [split x, split y, low] at agree
    have top : x / 2^k % 2 = y / 2^k % 2 := by omega
    obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp top
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨a,b,?_⟩
    have eq := congrArg (fun z => 2^k*z) h
    simp only [Nat.mul_add, Nat.mul_left_comm (2^k) a, Nat.mul_left_comm (2^k) b,
      ← Nat.pow_succ] at eq
    have h₁ := Nat.mod_add_div x (2^k)
    have h₂ := Nat.mod_add_div y (2^k)
    change x + a * 2^k.succ = y + b * 2^k.succ
    omega

theorem lift_of_flip (flip : Flip f) : Lift f := by
  intro n k q
  apply parity_injective flip
  intro i hi
  change run f (n + 2^(k+1)*q) (i+1) % 2 = _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
  rw [Nat.add_right_comm i d 1, Nat.pow_add, Nat.pow_add (2 : Nat) i d,
    Nat.mul_assoc, Nat.mul_assoc (2^i), flip_mul flip, flip_mul flip]
  rfl

private theorem run_shift (lift : Lift f) (x y k t q : Nat)
    (same : y % 2^(k+t+1) = (x+2^(k+t)*q) % 2^(k+t+1)) :
    run f y t % 2^(k+1) = (run f x t + 2^k*q) % 2^(k+1) := by
  induction t generalizing x y with
  | zero => exact same
  | succ t ih =>
    rw [run, run]
    apply ih
    let j := k + t
    have reduce (n : Nat) :
        f n % 2^(j+1) = f (n % 2^(j+2)) % 2^(j+1) := by
      have h := lift (n%2^(j+2)) j (2*(n/2^(j+2)))
      rw [← Nat.mul_assoc, ← Nat.pow_succ, Nat.mod_add_div,
        ← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_mul_mod_self_left] at h
      exact h
    change y % 2^(j+2) = (x+2^(j+1)*q) % 2^(j+2) at same
    rw [reduce y, same, ← reduce, lift]

theorem flip_iff_lift : Flip f ↔ Lift f := by
  refine ⟨lift_of_flip, fun lift n t => ?_⟩
  simpa using run_shift lift n (n+2^t) 0 t 1 (by simp)

theorem error_lift (lift : Lift f) (near : Near f B) (n k q : Nat) :
    error f B (n + 2^(k+1)*q) % 2^(k+1) = error f B n % 2^(k+1) := by
  obtain ⟨a,b,first⟩ := Nat.mod_eq_mod_iff.mp (lift n k q)
  obtain ⟨c,d,second⟩ := Nat.mod_eq_mod_iff.mp (step_lift n k q)
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨a+d,b+c,?_⟩
  have low := (near n).2
  have high := (near (n + 2^(k+1)*q)).2
  rw [Nat.add_mul, Nat.add_mul]
  unfold error
  omega

/-- If the modulus exceeds twice the budget, congruence forces exact
equality of the two signed discrepancies. -/
theorem periodic_error (lift : Lift f) (near : Near f B) (n k q : Nat)
    (large : 2*B < 2^(k+1)) :
    f (n + 2^(k+1)*q) + step n = step (n + 2^(k+1)*q) + f n := by
  have bound (x : Nat) : error f B x < 2^(k+1) := by
    have := near x
    unfold error
    omega
  have h := error_lift lift near n k q
  rw [Nat.mod_eq_of_lt (bound _), Nat.mod_eq_of_lt (bound _)] at h
  have := near n
  have := near (n + 2^(k+1)*q)
  unfold error at h
  omega

/-- Even the smaller modulus strictly above B fixes the *support* of
the error. A single changed input forces a whole changed progression. -/
theorem periodic_support (lift : Lift f) (near : Near f B) (n k q : Nat)
    (large : B < 2^(k+1)) :
    f (n + 2^(k+1)*q) = step (n + 2^(k+1)*q) ↔ f n = step n := by
  have test (x : Nat) : f x = step x ↔ error f B x % 2^(k+1) = B := by
    constructor
    · intro eq
      rw [error, eq, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt large]
    · intro mod
      have := near x
      have small : error f B x < 2^(k+1) := by
        apply Nat.lt_of_not_ge
        intro le
        rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by unfold error at *; omega)] at mod
        unfold error at *
        omega
      rw [Nat.mod_eq_of_lt small] at mod
      unfold error at mod
      omega
  rw [test, test n, error_lift lift near]

/-- At least one common position in every block must change. -/
theorem changed_progression (flip : Flip f) (near : Near f B) (diff : f ≠ step)
    (r : Nat) (large : B < 2^(r+1)) :
    ∃ a < 2^(r+1), ∀ q, f (a + 2^(r+1)*q) ≠ step (a + 2^(r+1)*q) := by
  obtain ⟨x,changed⟩ : ∃ x, f x ≠ step x := by
    apply Classical.byContradiction
    intro no
    exact diff (funext (fun x => Classical.byContradiction (fun h => no ⟨x,h⟩)))
  let a := x % 2^(r+1)
  have eq := periodic_support (lift_of_flip flip) near a r (x/2^(r+1)) large
  have repr : a + 2^(r+1)*(x/2^(r+1)) = x := Nat.mod_add_div _ _
  rw [repr] at eq
  refine ⟨a, Nat.mod_lt x (Nat.two_pow_pos _), fun q same => changed ?_⟩
  exact eq.mpr ((periodic_support (lift_of_flip flip) near a r q large).mp same)

/-- Change only the final residue in a block. -/
def lastRow (r n : Nat) : Nat :=
  if n % 2^(r+1) + 1 = 2^(r+1) then step n + 2^r else step n

theorem lastRow_lift (r : Nat) : Lift (lastRow r) := by
  intro n k q
  by_cases small : k+1 ≤ r
  · have same (x : Nat) : lastRow r x % 2^(k+1) = step x % 2^(k+1) := by
      unfold lastRow
      split
      · have div := Nat.pow_dvd_pow 2 small
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
      · rfl
    rw [same, step_lift]
    exact Nat.add_mod_eq_add_mod_right _ (same _).symm
  · have low : (n + 2^(k+1)*q) % 2^(r+1) = n % 2^(r+1) := by
      have d := Nat.pow_dvd_pow 2 (show r+1 ≤ k+1 by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd d q),
        Nat.add_zero, Nat.mod_mod]
    unfold lastRow
    rw [low]
    split
    · rw [Nat.add_right_comm (step n)]
      exact Nat.add_mod_eq_add_mod_right _ (step_lift _ _ _)
    · exact step_lift _ _ _

/-- For 2^r ≤ B < 2^(r+1), r ≥ 1, the lower bound of one changed
position in every block of 2^(r+1) is attained with exact halving
and the 1,2 cycle. This is sharpness for the local rules alone. -/
theorem sharp_support (r : Nat) (pos : 0 < r) (lo : 2^r ≤ B) (hi : B < 2^(r+1)) :
    (∀ g, Flip g → Near g B → g ≠ step →
      ∃ a < 2^(r+1), ∀ q, g (a + 2^(r+1)*q) ≠ step (a + 2^(r+1)*q)) ∧
    Flip (lastRow r) ∧ Near (lastRow r) B ∧ lastRow r 1 = 2 ∧
    (∀ n, lastRow r (2*n) = n) ∧
    (∀ a < 2^(r+1), ∀ q, lastRow r (a + 2^(r+1)*q) ≠ step (a + 2^(r+1)*q) ↔
      a+1 = 2^(r+1)) := by
  refine ⟨fun _ flip near diff => changed_progression flip near diff r hi,
    flip_iff_lift.mpr (lastRow_lift r), fun n => ?_, ?_, fun n => ?_, fun a ha q => ?_⟩
  · unfold lastRow
    split <;> omega
  · have big : 2 < 2^(r+1) := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 1 < r+1 by omega)
    rw [lastRow, Nat.mod_eq_of_lt (show 1 < 2^(r+1) by omega), if_neg (by omega)]
    rfl
  · have parity : (2*n % 2^(r+1)) % 2 = 0 := by
      have d : 2 ∣ 2^(r+1) := Nat.pow_dvd_pow 2 (show 1 ≤ r+1 by omega)
      rw [Nat.mod_mod_of_dvd _ d, Nat.mul_mod_right]
    have even := Nat.two_pow_mod_two_eq_zero.mpr (show 0 < r+1 by omega)
    rw [lastRow, if_neg (by omega)]
    simp [step]
  · rw [lastRow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have p := Nat.two_pow_pos r
    split <;> omega

/-- The same lower two output bits on the 1 mod 4 row force
that entire row to be unchanged. -/
theorem row_one (lift : Lift f) (near : Near f 2) (one : f 1 = 2)
    (n : Nat) (res : n % 4 = 1) : f n = step n := by
  have h := (periodic_support lift near 1 1 (n/4) (by decide)).mpr one
  rw [show 1 + 2^(1+1)*(n/4) = n by omega] at h
  exact h

/-- Each of the two remaining rows differs by zero or exactly two. -/
theorem row_choices (lift : Lift f) (near : Near f 2) (one : f 1 = 2)
    (n : Nat) (odd : n % 2 = 1) :
    f n = step n ∨ f n = step n + 2 ∨ f n + 2 = step n := by
  have congr := error_lift lift near 1 0 (n/2)
  rw [show 1 + 2^(0+1)*(n/2) = n by omega] at congr
  have bound := near n
  unfold error at congr
  rw [one, show step 1 = 2 by rfl] at congr
  omega

/-- The two signs in the nonzero case can be chosen separately
on the 3 and 7 rows modulo 8. -/
theorem row_eight (lift : Lift f) (near : Near f 2) (n : Nat) :
    f n + step (n%8) = step n + f (n%8) := by
  have h := periodic_error lift near (n%8) 2 (n/8) (by decide)
  rw [show n%8 + 2^(2+1)*(n/8) = n by omega] at h
  exact h

/-- The two Booleans specify the positive signs at 3 and 7 modulo 8.
The positive-positive choice is exactly `neighbor`. -/
def variant (a b : Bool) (n : Nat) : Nat :=
  if n%8 = 3 ∧ a = false ∨ n%8 = 7 ∧ b = false then neighbor n - 4
  else neighbor n

theorem variant_positive : variant true true = neighbor := by
  funext n
  simp [variant]

private theorem enough (n : Nat) (row : n%8 = 3 ∨ n%8 = 7) :
    4 ≤ neighbor n ∧ neighbor n = step n + 2 := by
  rw [neighbor, if_pos (by omega : n%4 = 3), step, if_neg (by omega)]
  omega

theorem variant_lift (a b : Bool) : Lift (variant a b) := by
  intro n k q
  by_cases small : k+1 ≤ 2
  · have same (x : Nat) : variant a b x % 2^(k+1) = neighbor x % 2^(k+1) := by
      have div : 2^(k+1) ∣ 4 := Nat.pow_dvd_pow 2 small
      rw [← Nat.mod_mod_of_dvd _ div, ← Nat.mod_mod_of_dvd (neighbor x) div]
      unfold variant
      split
      next h =>
        have := enough x (by grind)
        rw [← Nat.mod_eq_sub_mod this.1]
      next => rfl
    rw [same, neighbor_lift]
    exact Nat.add_mod_eq_add_mod_right _ (same _).symm
  · have low : (n + 2^(k+1)*q) % 8 = n % 8 := by
      have d : 8 ∣ 2^(k+1) := Nat.pow_dvd_pow 2 (show 3 ≤ k+1 by omega)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd d q),
        Nat.add_zero, Nat.mod_mod]
    unfold variant
    rw [low]
    split
    next h =>
      have row : n%8 = 3 ∨ n%8 = 7 := by grind
      have left := enough (n + 2^(k+1)*q) (by rwa [low])
      have right := enough n row
      obtain ⟨u,v,eq⟩ := Nat.mod_eq_mod_iff.mp (neighbor_lift n k q)
      apply Nat.mod_eq_mod_iff.mpr
      exact ⟨u,v,by omega⟩
    next => exact neighbor_lift _ _ _

theorem variant_spec (a b : Bool) :
    Near (variant a b) 2 ∧ (∀ n, variant a b (2*n) = n) ∧ variant a b 1 = 2 := by
  refine ⟨fun n => ?_, fun n => ?_, rfl⟩
  · unfold variant
    split
    next h =>
      have := enough n (by grind)
      omega
    next => exact neighbor_spec.1 n
  · simp [variant, show (2*n)%8 ≠ 3 by omega, show (2*n)%8 ≠ 7 by omega,
      neighbor_spec.2.1 n]

theorem variant_injective (a b c d : Bool) (eq : variant a b = variant c d) :
    a = c ∧ b = d := by
  have h₃ := congrFun eq 3
  have h₇ := congrFun eq 7
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [variant, neighbor, step] at h₃ h₇ ⊢

theorem variant_ne_step (a b : Bool) : variant a b ≠ step := by
  intro eq
  have h := congrFun eq 3
  cases a <;> simp [variant, neighbor, step] at h

theorem five_rules_iff :
    (Flip f ∧ Near f 2 ∧ f 1 = 2 ∧ (∀ n, f (2*n) = n)) ↔
    (f = step ∨ ∃ a b, f = variant a b) := by
  constructor
  · rintro ⟨flip, near, one, even⟩
    have lift := lift_of_flip flip
    have off (n : Nat) (res : n%4 ≠ 3) : f n = step n := by
      by_cases parity : n%2 = 0
      · have h := even (n/2)
        rw [show 2*(n/2) = n by omega] at h
        rw [step, if_pos parity, h]
      · exact row_one lift near one n (by omega)
    by_cases same : f 3 = step 3
    · left
      funext n
      by_cases res : n%4 = 3
      · have h := (periodic_support lift near 3 1 (n/4) (by decide)).mpr same
        rw [show 3 + 2^(1+1)*(n/4) = n by omega] at h
        exact h
      · exact off _ res
    · right
      have diff : f 7 ≠ step 7 := mt (periodic_support lift near 3 1 1 (by decide)).mp same
      have three := row_choices lift near one 3 (by decide)
      have seven := row_choices lift near one 7 (by decide)
      rw [show step 3 = 5 by rfl] at same three
      rw [show step 7 = 11 by rfl] at diff seven
      refine ⟨decide (f 3 = 7), decide (f 7 = 13), ?_⟩
      funext n
      have h := row_eight lift near n
      by_cases res : n%4 = 3
      · rcases show n%8 = 3 ∨ n%8 = 7 by omega with r | r
        · rw [r, show step 3 = 5 by rfl] at h
          simp [variant, neighbor, res, r]
          split <;> omega
        · rw [r, show step 7 = 11 by rfl] at h
          simp [variant, neighbor, res, r]
          split <;> omega
      · simp [variant, neighbor, res, show n%8 ≠ 3 by omega, show n%8 ≠ 7 by omega,
          off n res]
  · rintro (rfl | ⟨a,b,rfl⟩)
    · exact ⟨flip_iff_lift.mpr step_lift, fun _ => by omega, rfl, by simp [step]⟩
    · obtain ⟨near, even, one⟩ := variant_spec a b
      exact ⟨flip_iff_lift.mpr (variant_lift a b), near, one, even⟩

theorem fixed_three (three : f 3 = 3) (t : Nat) : run f 3 t = 3 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, three, ih]

theorem cycle_seven (lift : Lift f) (near : Near f 2) (one : f 1 = 2)
    (even : ∀ n, f (2*n) = n) (seven : f 7 = 9) :
    run f 7 3 = 7 ∧ ∀ t, run f 7 t ≠ 1 := by
  have nine : f 9 = 14 := row_one lift near one 9 (by decide)
  have fourteen : f 14 = 7 := even 7
  constructor
  · change f (f (f 7)) = 7
    rw [seven, nine, fourteen]
  · intro t
    suffices run f 7 t ≠ 1 ∧ run f 9 t ≠ 1 ∧ run f 14 t ≠ 1 from this.1
    induction t with
    | zero => simp [run]
    | succ t ih =>
      rw [run, run, run, seven, nine, fourteen]
      exact ⟨ih.2.1, ih.2.2, ih.1⟩

/-- Exhaustion of the five possible rules by their values at 3 and 7.
The zero-discrepancy option at 3 forces zero at 7 as well. -/
theorem classify (lift : Lift f) (near : Near f 2) (one : f 1 = 2)
    (even : ∀ n, f (2*n) = n) :
    f = step ∨ f = neighbor ∨ f 3 = 3 ∨ f 7 = 9 := by
  rcases five_rules_iff.mp ⟨flip_iff_lift.mpr lift, near, one, even⟩ with eq | ⟨a,b,rfl⟩
  · exact .inl eq
  cases a with
  | false => exact .inr (.inr (.inl rfl))
  | true =>
    cases b with
    | false => exact .inr (.inr (.inr rfl))
    | true => exact .inr (.inl variant_positive)

/-- Universal convergence excludes all but the original map and
the candidate using (3n+5)/2 on the 3 mod 4 row. -/
theorem halts_candidates (lift : Lift f) (near : Near f 2) (one : f 1 = 2)
    (even : ∀ n, f (2*n) = n) (halts : Halts f) :
    f = step ∨ f = neighbor := by
  rcases classify lift near one even with h | h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨t, hit⟩ := halts 3 (by decide)
    rw [fixed_three h] at hit
    contradiction
  · obtain ⟨t, hit⟩ := halts 7 (by decide)
    exact ((cycle_seven lift near one even h).2 t hit).elim

/-! ## Comparing the surviving rules -/

/-- The extra four in the initial translation is lost in the last
odd step, where the usual 3n+1 branch takes over. -/
theorem neighbor_run (r u : Nat) (hu : u%2 = 1) (big : 5 < 2^(r+1)*u) :
    run neighbor (2^(r+1)*u-5) (r+1) = 3^(r+1)*u-7 := by
  induction r generalizing u with
  | zero =>
    change neighbor (2*u-5) = 3*u-7
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega
  | succ r ih =>
    change 5 < 2^(r+2)*u at big
    have eq : 2^(r+2)*u = 2*(2^(r+1)*u) := by rw [Nat.pow_succ', Nat.mul_assoc]
    have div : 2^(r+2)*u = 4*(2^r*u) := by
      rw [Nat.pow_add, Nat.mul_comm (2^r) (2^2), Nat.mul_assoc]
    have big' : 5 < 2^(r+1)*(3*u) := by
      rw [Nat.mul_left_comm (2^(r+1)) 3]
      omega
    have first : neighbor (2^(r+2)*u-5) = 2^(r+1)*(3*u)-5 := by
      rw [neighbor, if_pos (by omega), step, if_neg (by omega), Nat.mul_left_comm (2^(r+1)) 3]
      omega
    rw [run, first, ih (3*u) (by omega) big',
      Nat.pow_succ (3 : Nat) (r+1), Nat.mul_assoc]

private theorem shape (n : Nat) :
    n = 2 * neighbor n ∨
    (n%4 = 1 ∧ 2 * neighbor n = 3*n+1) ∨
    (n%4 = 3 ∧ 2 * neighbor n = 3*n+5) := by
  unfold neighbor step
  split <;> split <;> omega

/-- Even an injective relabeling intertwining the two maps is
impossible. Both possible images of 5 have only an even predecessor,
whereas 3 and 10 are distinct T-predecessors of 5. -/
theorem no_embedding (c : Nat → Nat) (inj : ∀ x y, c x = c y → x = y)
    (comm : ∀ x, neighbor (c x) = c (step x)) : False := by
  have row (x y : Nat) (eq : step x = y) :
      c x = 2 * c y ∨ (c x%4 = 1 ∧ 2*c y = 3*c x+1) ∨
        (c x%4 = 3 ∧ 2*c y = 3*c x+5) := by
    simpa only [comm, eq] using shape (c x)
  have a := row 1 2 rfl
  have b := row 2 1 rfl
  have d := row 4 2 rfl
  have diff : c 1 ≠ c 2 := fun h => by have := inj 1 2 h; omega
  have diff' : c 1 ≠ c 4 := fun h => by have := inj 1 4 h; omega
  have four : c 4 = 4 := by omega
  have eight : c 8 = 8 := by have := row 8 4 rfl; omega
  have five : c 5 = 5 ∨ c 5 = 16 := by have := row 5 8 rfl; omega
  have unique (x : Nat) (eq : step x = 5) : c x = 2 * c 5 := by
    have := row x 5 eq
    omega
  have := inj 3 10 ((unique 3 rfl).trans (unique 10 rfl).symm)
  omega

end CollatzTwoUnit
