import Lattice2465Base

/-!
The original integer map in Albertin, Bradshaw and Nguyen, §5, Open Problem 1.
No sign condition, distinctness assumption or restriction to least periods is
needed. With all-even frequency at least 24/65, the affine multiplier around a period
is strictly below one, so a return forces every starting coordinate nonnegative.
-/

namespace Lattice2465

variable {n : Nat}

/-- True exactly when *all* entries are even. -/
def allEven (z : Fin n → Int) : Bool := decide (∀ i, z i % 2 = 0)

/-- The shared branch acts also on even entries when some other entry is odd. -/
def C (z : Fin n → Int) : Fin n → Int :=
  if allEven z then fun i => z i / 2
  else fun i => (3 * z i + z i % 2) / 2

def orbit (z : Fin n → Int) : Nat → (Fin n → Int)
  | 0 => z
  | t+1 => C (orbit z t)

/-- Count all-even inputs up to, but excluding, time p. -/
def evenCount (z : Fin n → Int) : Nat → Nat
  | 0 => 0
  | t+1 => evenCount z t + (if allEven (orbit z t) then 1 else 0)

def activeAt (z : Fin n → Int) (t : Nat) : Bool := !(allEven (orbit z t))

def activeCount (z : Fin n → Int) : Nat → Nat
  | 0 => 0
  | t+1 => activeCount z t + (if activeAt z t then 1 else 0)

theorem count_sum (z : Fin n → Int) (p : Nat) :
    activeCount z p + evenCount z p = p := by
  induction p with
  | zero => rfl
  | succ t ih =>
    rw [activeCount, evenCount, activeAt]
    cases allEven (orbit z t) <;> simp <;> omega

/-- Exact integer comparisons replace estimates involving logarithms.
Take v-th powers and compare with (x^u)^p and (y^v)^p. -/
private theorem comparePowers {x y u v a p : Nat} (hp : 0 < p) (hx : 0 < x)
    (lt : x^u < y^v) (ratio : v*a ≤ u*p) : (x : Int)^a < (y : Int)^p := by
  have powers : (x^a)^v < (y^p)^v := by
    calc
      _ = x^(v*a) := by rw [← Nat.pow_mul, Nat.mul_comm a v]
      _ ≤ (x^u)^p := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hx ratio
      _ < (y^v)^p := Nat.pow_lt_pow_left lt (Nat.ne_of_gt hp)
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm v p]
  have nat : x^a < y^p := Nat.lt_of_not_ge fun h =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_left h v) powers
  have h := Int.ofNat_lt.mpr nat
  rw [Int.natCast_pow, Int.natCast_pow] at h
  exact h

private theorem contract {p a : Nat} (hp : 0 < p) (ratio : 65*a ≤ 41*p) :
    (3 : Int)^a < 2^p :=
  comparePowers (x := 3) (y := 2) hp (by decide) (by decide) ratio

/-- Drop all nonnegative corrections in the period equation. -/
theorem affine_lower (z : Fin n → Int) (i : Fin n) (t : Nat) :
    (3 : Int)^(activeCount z t) * z i ≤ 2^t * orbit z t i := by
  induction t with
  | zero => simp [activeCount, orbit]
  | succ t ih =>
    rw [activeCount, activeAt, orbit, C, Int.pow_succ 2]
    cases h : allEven (orbit z t) with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have even := (decide_eq_true_iff.mp h) i
      have eq : 2 * (orbit z t i / 2) = orbit z t i := by omega
      rw [Int.mul_assoc, eq]
      exact ih
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hl : 3 * orbit z t i ≤
          2 * ((3 * orbit z t i + orbit z t i % 2) / 2) := by omega
      rw [Int.pow_succ]
      calc
        _ = 3 * (3 ^ activeCount z t * z i) := by ac_rfl
        _ ≤ 3 * (2 ^ t * orbit z t i) := Int.mul_le_mul_of_nonneg_left ih (by decide)
        _ = 2 ^ t * (3 * orbit z t i) := by ac_rfl
        _ ≤ 2 ^ t * (2 * ((3 * orbit z t i + orbit z t i % 2) / 2)) :=
          Int.mul_le_mul_of_nonneg_left hl (Int.pow_nonneg (by decide))
        _ = _ := by rw [Int.mul_assoc]

/-- If the all-even fraction were less than 24/65 and the period
less than 149, the fraction would have to be at most 31/84. Indeed
65*(84*e-31*p) + 84*(24*p-65*e) = p, so the two parenthesized integers
cannot both be positive. But 3^53 > 2^84 then prevents a positive entry
from returning. -/
theorem high_of_short (z : Fin n → Int) (p : Nat) (hp : 0 < p)
    (closed : orbit z p = z) (nn : ∀ i, 0 ≤ z i) (nz : ∃ i, z i ≠ 0)
    (small : p < 149) : 24*p ≤ 65*evenCount z p := by
  apply Nat.le_of_not_gt
  intro low
  have total := count_sum z p
  have ratio : 53*p ≤ 84*activeCount z p := by omega
  have expand : (2 : Int)^p < 3^(activeCount z p) :=
    comparePowers (x := 2) (y := 3) (by omega) (by decide) (by decide) ratio
  obtain ⟨i, hi⟩ := nz
  have h := affine_lower z i p
  rw [closed] at h
  exact Int.not_lt_of_ge h (Int.mul_lt_mul_of_pos_right expand
    (by have := nn i; omega))

private theorem nonnegative (z : Fin n → Int) (p : Nat) (hp : 0 < p)
    (closed : orbit z p = z) (ratio : 65 * activeCount z p ≤ 41 * p)
    (t : Nat) (i : Fin n) : 0 ≤ orbit z t i := by
  induction t with
  | zero =>
    rw [orbit]
    apply Int.le_of_not_gt
    intro neg
    have h := affine_lower z i p
    rw [closed] at h
    exact Int.not_lt.mpr h (Int.mul_lt_mul_of_neg_right (contract hp ratio) neg)
  | succ t ih =>
    rw [orbit, C]
    split <;> dsimp only <;> omega

private def atNat (z : Fin n → Int) (t : Nat) (i : Fin n) := (orbit z t i).toNat

private theorem branch_nat (z : Fin n → Int)
    (hn : ∀ t i, 0 ≤ orbit z t i) (t : Nat) :
    activeAt z t = true ↔ ∃ i, atNat z t i % 2 = 1 := by
  simp only [activeAt, allEven, atNat, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro i
    have := hn t i
    have notOdd := (not_exists.mp no) i
    omega
  · rintro ⟨i, odd⟩ even
    have := hn t i
    have := even i
    omega

private theorem step_nat (z : Fin n → Int)
    (hn : ∀ t i, 0 ≤ orbit z t i) (t : Nat) (i : Fin n) :
    atNat z (t+1) i =
      if activeAt z t then (3 * atNat z t i + 1) / 2 else atNat z t i / 2 := by
  have := hn t i
  simp only [atNat, activeAt, orbit, C]
  cases allEven (orbit z t) <;> simp only [Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem positive_entry (z : Fin n → Int)
    (branch : ∀ t, activeAt z t = true ↔ ∃ i, atNat z t i % 2 = 1)
    (step : ∀ t i, atNat z (t+1) i =
      if activeAt z t then (3 * atNat z t i + 1) / 2 else atNat z t i / 2)
    (p : Nat) (hp : 0 < activeCount z p) :
    ∃ i, 0 < atNat z 0 i := by
  apply Classical.byContradiction
  intro h
  have vanish (t : Nat) (i : Fin n) : atNat z t i = 0 := by
    induction t with
    | zero =>
      have := (not_exists.mp h) i
      omega
    | succ t ih => rw [step, ih]; split <;> decide
  have cnt (t : Nat) : activeCount z t = 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hnot : activeAt z t ≠ true := by
        intro ha
        obtain ⟨i, hi⟩ := (branch t).mp ha
        rw [vanish] at hi
        contradiction
      rw [activeCount, if_neg hnot, ih]
  exact Nat.not_lt.mpr (Nat.le_of_eq (cnt p)) hp

/-- A single entry achieves the maximum throughout the orbit. -/
private theorem fixed_max (z : Fin n → Int)
    (branch : ∀ t, activeAt z t = true ↔ ∃ i, atNat z t i % 2 = 1)
    (step : ∀ t i, atNat z (t+1) i =
      if activeAt z t then (3 * atNat z t i + 1) / 2 else atNat z t i / 2)
    (nz : ∃ i, 0 < atNat z 0 i) :
    ∃ j, (∀ t i, atNat z t i ≤ atNat z t j) ∧ ∀ t, 0 < atNat z t j := by
  obtain ⟨k, hk⟩ := nz
  have hmem : atNat z 0 k ∈ List.ofFn (atNat z 0) := List.mem_ofFn.mpr ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.max_mem (List.ne_nil_of_mem hmem))
  have upper (t : Nat) (i : Fin n) : atNat z t i ≤ atNat z t j := by
    induction t with
    | zero =>
      rw [hj]
      exact List.le_max_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | succ t ih => rw [step, step]; split <;> omega
  refine ⟨j, upper, ?_⟩
  intro t
  induction t with
  | zero => exact Nat.lt_of_lt_of_le hk (upper 0 k)
  | succ t ih =>
    rw [step]
    split
    · omega
    · next he =>
        have h : atNat z t j % 2 ≠ 1 := fun ho => he ((branch t).mpr ⟨j, ho⟩)
        omega

/-- A high frequency cycle, retaining the original coordinate trajectories
and counter. A positive active count or a nonzero coordinate rules out
the all-zero fixed point. -/
theorem highReduction (z : Fin n → Int) (p : Nat) (hp : 0 < p)
    (closed : orbit z p = z) (ratio : 24*p ≤ 65*evenCount z p)
    (nonzero : (∃ i, z i ≠ 0) ∨ 0 < activeCount z p) :
    ∃ c : Cycle n, c.period = p ∧ c.a = activeCount z ∧
      ∀ t i, (c.v t i : Int) = orbit z t i := by
  have ra : 65 * activeCount z p ≤ 41 * p := by
    have := count_sum z p
    omega
  have hn := nonnegative z p hp closed ra
  have branch := branch_nat z hn
  have step := step_nat z hn
  have nz : ∃ i, 0 < atNat z 0 i := by
    rcases nonzero with ⟨i, hi⟩ | hpos
    · refine ⟨i, ?_⟩
      have h := hn 0 i
      simp only [atNat, orbit] at *
      omega
    · exact positive_entry z branch step p hpos
  obtain ⟨j, upper, positive⟩ := fixed_max z branch step nz
  have per (t : Nat) : orbit z (t+p) = orbit z t := by
    induction t with
    | zero => simpa [orbit] using closed
    | succ t ih => rw [Nat.succ_add, orbit, orbit, ih]
  exact ⟨{
    v := atNat z
    x := fun t => atNat z t j
    active := activeAt z
    a := activeCount z
    period := p
    pos := hp
    periodic := fun t => by funext i; simp only [atNat, per t]
    count0 := rfl
    count := fun _ => rfl
    ratio := ra
    branch := branch
    step := step
    upper := upper
    attains := fun _ => ⟨j, rfl⟩
    maxstep := fun t => step t j
    positive := positive
  }, rfl, rfl, fun t i => Int.toNat_of_nonneg (hn t i)⟩

/-- Reduction for every positive return time, counting all-even inputs directly. -/
theorem integerReduction (z : Fin n → Int) (p : Nat) (hp : 0 < p)
    (closed : orbit z p = z) (ratio : 65 * evenCount z p = 24 * p) :
    ∃ c : Cycle n, ExactRatio c := by
  have total := count_sum z p
  obtain ⟨c, per, cnt, _⟩ :=
    highReduction z p hp closed (Nat.le_of_eq ratio.symm) (.inr (by omega))
  refine ⟨c, ?_⟩
  rw [ExactRatio, cnt, per]
  omega

end Lattice2465
