import CollatzGapLanguage
import CollatzGapCorrection

/-!
# A growing seed bound from ternary support on one orbit

Write M_i = 3^i / 2^(clocks a i). Select any r distinct odd indices,
possibly far apart. If M_i^q ≤ K r^p at those indices and A^p < B^q,
then the initial value of any distinct, no-drop segment with the given
support bound tends to infinity with r. This does not assert the
existence of enough such indices on an arbitrary orbit.
-/

namespace CollatzSeedBound

open CollatzTernaryHistory CollatzGapLanguage CollatzGapCorrection

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

def Stays (y : Nat → Nat) (n : Nat) := ∀ i ≤ n, y 0 ≤ y i

/-- The parameters of a ternary support estimate and the associated
height above which the accumulated correction costs a factor of two. -/
structure Budget (A B C L : Nat) : Prop where
  branches : 1 < A
  base : 1 < B
  cost : 2*A*B + C*A ≤ C*B
  cutoff : 10*(C*A^L) ≤ 3*B^L

theorem two_budget : Budget 2 3 12 10 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem paired_budget : Budget 7 9 63 22 :=
  ⟨by decide, by decide, by decide, by decide⟩

variable {A B C L : Nat}

private theorem scaled_step (tr : Trace g y a n) (i : Nat) (hi : i < n) :
    let d := fun j => 2^(clocks a j)
    3 * (d i * y i) ≤ d (i+1) * y (i+1) ∧
    d (i+1) * y (i+1) ≤ 3 * (d i * y i) + 5 * d i := by
  dsimp only
  rw [clocks, Nat.pow_add, Nat.mul_assoc, tr.link i hi, Nat.mul_add,
    Nat.mul_left_comm _ 3]
  have h : offset g (a i) ≤ 5 := by unfold offset; split <;> omega
  have le := Nat.mul_le_mul_left (2^(clocks a i)) h
  rw [Nat.mul_comm _ 5] at le
  omega

/-- Any prefix of the segment has the same visit bound. -/
theorem prefix_sparse (s : Sparse A B y n) (j : Nat) (hj : j ≤ n) :
    Sparse A B y j := by
  intro m ts nd low
  exact s m ts nd (fun i hi =>
    ⟨Nat.le_trans (low i hi).1 hj, (low i hi).2⟩)

/-- A uniform multiplier estimate, valid simultaneously at every
selected time, even when the segment starts below the shell cutoff. -/
theorem distortion (b : Budget A B C L) (tr : Trace g y a n)
    (nd : Distinct y n) (st : Stays y n) (s : Sparse A B y n)
    (i : Nat) (hi : i ≤ n) :
    2^(clocks a i) * y i ≤ 2 * (3^i * max (y 0) (B^L+1)) := by
  exact correction_odd A B C L b.base b.cost b.cutoff y (fun j => 2^(clocks a j)) i rfl
    (fun j hj => scaled_step tr j (by omega))
    (fun j hj => by have := tr.odd j (by omega); omega)
    (prefix_sparse s i hi)
    (fun j hj => tr.odd j (by omega))
    (fun j hj k hk => nd j (by omega) k (by omega))
    (fun j hj => st j (by omega))

/-- A finite inequality, allowing any threshold R for M_i^q.
A list of more than 2·A^m visits forces at least one state ≥ B^m. -/
theorem seed_bound (b : Budget A B C L) (tr : Trace g y a n)
    (nd : Distinct y n) (st : Stays y n) (s : Sparse A B y n)
    (m q R : Nat) (ts : List Nat) (unique : ts.Nodup)
    (many : 2*A^m < ts.length)
    (slow : ∀ i ∈ ts, i ≤ n ∧ (3^i)^q ≤ R * (2^(clocks a i))^q) :
    (B^m)^q ≤ R * (2 * max (y 0) (B^L+1))^q := by
  have tall : ∃ i ∈ ts, B^m ≤ y i := by
    apply Classical.byContradiction
    intro no
    have small (i : Nat) (mem : i ∈ ts) : i ≤ n ∧ y i < B^m :=
      ⟨(slow i mem).1, Nat.lt_of_not_ge (fun h => no ⟨i, mem, h⟩)⟩
    exact Nat.not_lt_of_ge (s m ts unique small) many
  obtain ⟨i, mem, high⟩ := tall
  obtain ⟨le, cap⟩ := slow i mem
  have est := distortion b tr nd st s i le
  let z := max (y 0) (B^L+1)
  let d := 2^(clocks a i)
  apply Nat.le_of_mul_le_mul_left (c := d^q) _ (Nat.pow_pos (Nat.two_pow_pos _))
  calc
    _ = (d*B^m)^q := (Nat.mul_pow _ _ _).symm
    _ ≤ (3^i * (2*z))^q := Nat.pow_le_pow_left
      (Nat.le_trans (Nat.mul_le_mul_left _ high) (by rw [Nat.mul_left_comm]; exact est)) _
    _ = (3^i)^q * (2*z)^q := Nat.mul_pow _ _ _
    _ ≤ (R*d^q) * (2*z)^q := Nat.mul_le_mul_right _ cap
    _ = _ := by dsimp [d, z]; ac_rfl

/-- Find the largest ternary scale whose support estimate is beaten. -/
private theorem level (A r k : Nat) (large : 1 < A) (many : 2*A^k < r) :
    ∃ m ≥ k, 2*A^m < r ∧ r ≤ 2*A^(m+1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases prev : 2*A^k < r
    · obtain ⟨m, ge, lo, hi⟩ := ih prev
      by_cases enough : r+1 ≤ 2*A^(m+1)
      · exact ⟨m, ge, by omega, enough⟩
      · have grow : A^(m+1) < A^(m+1+1) := Nat.pow_lt_pow_right large (Nat.lt_succ_self (m+1))
        exact ⟨m+1, by omega, by omega, by omega⟩
    · have grow : A^k < A^(k+1) := Nat.pow_lt_pow_right large (Nat.lt_succ_self k)
      exact ⟨k, Nat.le_refl _, many, by omega⟩

private theorem eventually_outgrows (a b c : Nat) (pos : 0 < a) (lt : a < b) :
    ∃ k, ∀ m ≥ k, c*a^m < b^m := by
  have grow (m : Nat) : (a+m)*a^m ≤ a*b^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have gain : (a+(m+1))*a ≤ (a+m)*b := calc
        _ = (a+m)*a+a := by rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
        _ ≤ (a+m)*a+(a+m) := by omega
        _ = (a+m)*(a+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ lt
      calc
        _ = ((a+(m+1))*a)*a^m := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((a+m)*b)*a^m := Nat.mul_le_mul_right _ gain
        _ = ((a+m)*a^m)*b := by ac_rfl
        _ ≤ a*b^m*b := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]
  refine ⟨a*c, fun m hm => ?_⟩
  have h := Nat.mul_lt_mul_of_pos_right (show a*c < a+m by omega) (Nat.pow_pos (n := m) pos)
  rw [Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h (grow m))

/-- For arbitrary fixed seed cap X and multiplier coefficient K, there
is a threshold on the number of selected times, uniform in the word
and its length. This is unboundedness on a restricted set of paths. -/
theorem unbounded (b : Budget A B C L) (p q K X : Nat) (rate : A^p < B^q) :
    ∃ r₀ : Nat, ∀ {g y a n}, Trace g y a n → Distinct y n → Stays y n →
      Sparse A B y n → ∀ ts : List Nat, ts.Nodup → r₀ ≤ ts.length →
      (∀ i ∈ ts, i ≤ n ∧ (3^i)^q ≤ (K * ts.length^p) * (2^(clocks a i))^q) →
      X < y 0 := by
  let z := max X (B^L+1)
  let c := K * (2*A)^p * (2*z)^q
  obtain ⟨k, wins⟩ := eventually_outgrows (A^p) (B^q) c (Nat.pow_pos
    (Nat.lt_trans (by decide) b.branches)) rate
  refine ⟨2*A^k+1, ?_⟩
  intro g y a n tr nd st s ts unique many slow
  obtain ⟨m, mk, lot, upper⟩ := level A ts.length k b.branches many
  have lower := seed_bound b tr nd st s m q (K * ts.length^p) ts unique lot slow
  apply Nat.lt_of_not_ge
  intro cap
  have small : max (y 0) (B^L+1) ≤ z :=
    Nat.max_le.mpr ⟨Nat.le_trans cap (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have size : ts.length ≤ 2*A*A^m := by rw [Nat.pow_succ', ← Nat.mul_assoc] at upper; exact upper
  apply Nat.not_le_of_gt (wins m mk)
  calc
    (B^q)^m = (B^m)^q := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ _ := lower
    _ ≤ K * (2*A*A^m)^p * (2*z)^q := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ small) _)
    _ = c * (A^p)^m := by
      dsimp [c]
      rw [Nat.mul_pow (2*A), ← Nat.pow_mul A m p, Nat.mul_comm m p, Nat.pow_mul]
      ac_rfl

end CollatzSeedBound
