import Std

/-! Compare two unrestricted ceiling orbits at scale seven.  Digits zero
and one are the two allowed orders of aligned Collatz gap pairs. -/
namespace CollatzPairScale

def step (w : Nat) := (9*w+7)/8
def digit (w : Nat) := 8*step w - 9*w

def orbit (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => step (orbit w k)

def allowed (w k : Nat) := ∀ i < k, digit (orbit w i) ≤ 1

theorem rounding (w : Nat) : 8*step w = 9*w + digit w ∧ digit w ≤ 7 := by
  unfold digit step
  omega

theorem scale_seven (w : Nat) :
    step (7*w) + (7*digit w)/8 = 7*step w := by
  unfold digit step
  omega

private theorem expand {x y : Nat} (h : y ≤ x) :
    step y + (x-y) ≤ step x ∧ 9*(x-y) ≤ 8*(step x-step y)+7 := by
  unfold step
  omega

theorem orbit_scale_le (w k : Nat) : orbit (7*w) k ≤ 7*orbit w k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := expand ih
    have := scale_seven (orbit w k)
    simp only [orbit]
    omega

def gap (w k : Nat) := 7*orbit w k - orbit (7*w) k

/-- Each disallowed digit permanently adds at least one to the discrepancy. -/
theorem gap_step (w k : Nat) :
    gap w k + 7*digit (orbit w k)/8 ≤ gap w (k+1) ∧
    9*gap w k ≤ 8*gap w (k+1)+7 := by
  have h := orbit_scale_le w k
  have := expand h
  have := scale_seven (orbit w k)
  simp only [gap, orbit]
  omega

/-- The next discrepancy depends only on the current one and the seed's
rounding digit. -/
theorem gap_step_exact (w k : Nat) :
    gap w (k+1) = gap w k + (gap w k + 7*digit (orbit w k))/8 := by
  have prev := orbit_scale_le w k
  have next := orbit_scale_le w (k+1)
  have left := rounding (orbit w k)
  have right := rounding (orbit (7*w) k)
  simp only [orbit] at next
  simp only [gap, orbit]
  omega

/-- A single comparison at the endpoint recognizes the entire allowed prefix. -/
theorem zero_iff_allowed (w k : Nat) : gap w k = 0 ↔ allowed w k := by
  induction k with
  | zero => simp [gap, orbit, allowed]
  | succ k ih =>
    have hg := (gap_step w k).1
    have hs := scale_seven (orbit w k)
    have hl := orbit_scale_le w k
    constructor
    · intro hz i hi
      have prev : gap w k = 0 := by omega
      by_cases h : i < k
      · exact ih.mp prev i h
      · have : i = k := by omega
        subst i
        omega
    · intro ha
      have prev := ih.mpr (fun i hi => ha i (by omega))
      have hd := ha k (by omega)
      unfold gap at prev ⊢
      have eq : orbit (7*w) k = 7*orbit w k := by omega
      simp only [orbit, eq]
      omega

/-- While both the seed and its sevenfold multiple remain in the subsystem,
the original orbit can use only exact divisions. -/
theorem joint_iff_power_dvd (w k : Nat) :
    (allowed w k ∧ allowed (7*w) k) ↔ 8^k ∣ w := by
  induction k generalizing w with
  | zero => simp [allowed]
  | succ k ih =>
    have shift (x i : Nat) : orbit (step x) i = orbit x (i+1) := by
      induction i with
      | zero => rfl
      | succ i hi => exact congrArg step hi
    have split (x : Nat) :
        allowed x (k+1) ↔ digit x ≤ 1 ∧ allowed (step x) k := by
      constructor
      · intro h
        refine ⟨h 0 (by omega), fun i hi => ?_⟩
        rw [shift]
        exact h _ (by omega)
      · rintro ⟨hd, h⟩ (_|i) hi
        · exact hd
        · rw [← shift]
          exact h i (by omega)
    rw [split, split]
    constructor
    · rintro ⟨⟨hd, h⟩, hd', h'⟩
      have advance : step (7*w) = 7*step w := by have := scale_seven w; omega
      have hw := (rounding w).1
      have hw' := (rounding (7*w)).1
      have divided : w = 8*(step w-w) := by omega
      have div : w = 8*(w/8) := by omega
      rw [advance] at h'
      have mult := ih (step w) |>.mp ⟨h, h'⟩
      have link : step w = 9*(w/8) := by unfold step; omega
      rw [link] at mult
      have hc : Nat.Coprime (8^k) 9 := by
        exact (show Nat.Coprime 8 9 by decide).pow_left k
      obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left mult
      exact ⟨q, by rw [Nat.pow_succ', Nat.mul_assoc]; omega⟩
    · rintro ⟨q, hq⟩
      let v := 8^k*q
      have hv : w = 8*v := by simpa [v, Nat.pow_succ', Nat.mul_assoc] using hq
      have hx : step w = 9*v := by unfold step; omega
      have hx' : step (7*w) = 7*step w := by unfold step; omega
      have hm : 8^k ∣ step w := ⟨9*q, by rw [hx]; dsimp [v]; ac_rfl⟩
      obtain ⟨h, h'⟩ := (ih (step w)).mpr hm
      rw [hx']
      refine ⟨⟨?_, h⟩, ?_, h'⟩ <;> unfold digit step <;> omega

/-- A positive seed cannot have only exact divisions from some time onward. -/
theorem nonzero_digit_after (w s : Nat) (positive : 0 < w) :
    ∃ i, s ≤ i ∧ 0 < digit (orbit w i) := by
  have positive_at (k : Nat) : 0 < orbit w k := by
    induction k with
    | zero => exact positive
    | succ k ih => have := rounding (orbit w k); simp only [orbit]; omega
  let v := orbit w s
  have shift (i : Nat) : orbit w (s+i) = orbit v i := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg step ih
  apply Classical.byContradiction
  intro empty
  have quiet (i : Nat) : digit (orbit v i) = 0 := by
    have no : ¬ 0 < digit (orbit w (s+i)) := fun h => empty ⟨s+i, by omega, h⟩
    rw [shift] at no
    omega
  have small (k : Nat) : allowed v k := fun i _ => Nat.le_trans (Nat.le_of_eq (quiet i)) (by decide)
  have scaled : allowed (7*v) v := by
    intro i _
    have eq := (zero_iff_allowed v i).mpr (small i)
    have le := orbit_scale_le v i
    unfold gap at eq
    have same : orbit (7*v) i = 7*orbit v i := by omega
    rw [same]
    have h := quiet i
    unfold digit step at h ⊢
    omega
  have div := (joint_iff_power_dvd v v).mp ⟨small v, scaled⟩
  have lower := Nat.le_of_dvd (positive_at s) div
  have upper : v < 8^v := Nat.lt_pow_self (by decide)
  omega

/-- Once a digit fails, the discrepancy eventually passes every integer
threshold. Each later nonzero digit increases a positive discrepancy. -/
theorem gap_unbounded_of_failure (w k : Nat) (positive : 0 < w)
    (fails : ¬ allowed w k) (threshold : Nat) :
    ∃ i, k ≤ i ∧ threshold ≤ gap w i := by
  have initial : 0 < gap w k := by
    have h : gap w k ≠ 0 := fun eq => fails ((zero_iff_allowed w k).mp eq)
    omega
  have later (i d : Nat) : gap w i ≤ gap w (i+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [Nat.add_succ]
      change gap w i ≤ gap w ((i+d)+1)
      have h := (gap_step w (i+d)).1
      omega
  have many (r : Nat) : ∃ i, k ≤ i ∧ r+1 ≤ gap w i := by
    induction r with
    | zero => exact ⟨k, Nat.le_refl _, initial⟩
    | succ r ih =>
      obtain ⟨i, hi, count⟩ := ih
      obtain ⟨j, hij, nonzero⟩ := nonzero_digit_after w i positive
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hold := later i d
      have update := gap_step_exact w (i+d)
      exact ⟨i+d+1, by omega, by omega⟩
  obtain ⟨i, hi, hr⟩ := many threshold
  exact ⟨i, hi, by omega⟩

/-- Testing for a discrepancy of eight eventually detects every failed
pair on the actual orbit of a fixed positive integer. -/
theorem all_allowed_iff_gap_below_eight (w : Nat) (positive : 0 < w) :
    (∀ k, allowed w k) ↔ ∀ k, gap w k < 8 := by
  constructor
  · intro all k
    rw [(zero_iff_allowed w k).mpr (all k)]
    decide
  · intro bounded k
    apply Classical.byContradiction
    intro failure
    obtain ⟨i, _, high⟩ := gap_unbounded_of_failure w k positive failure 8
    exact (Nat.not_lt_of_ge high) (bounded i)

example : gap 7 4 = 11 := by decide

end CollatzPairScale
