import CollatzBalancedPairs

/-!
Exact zero-run compression of the aligned-pair map 8 z = 9 w + e,
e = 0 or 1. No adjacent ones means consecutive 1 labels have at least
one zero between them. The lemma for a complete block applies at any length.
-/

namespace CollatzPairNo11

/-- The physical positive control for the solver. -/
theorem alternating_block {u v z : Nat} (zero : 8*v = 9*u) (one : 8*z = 9*v+1) :
    64*(17*z+8) = 81*(17*u+8) := by omega

/-- Each completed 01 block uses up another six factors of two. -/
theorem alternating_prefix {w e : Nat → Nat} {n k : Nat}
    (path : CollatzBalancedPairs.Path w e n) (room : 2*k ≤ n)
    (bits : ∀ j < k, e (2*j) = 0 ∧ e (2*j+1) = 1) :
    64^k ∣ 17*w 0+8 := by
  have transport (j : Nat) (hj : j ≤ k) :
      64^j*(17*w (2*j)+8) = 81^j*(17*w 0+8) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₀ := path.link (2*j) (by omega)
      have h₁ := path.link (2*j+1) (by omega)
      obtain ⟨eq₀, eq₁⟩ := bits j (by omega)
      rw [eq₀, Nat.add_zero] at h₀
      rw [eq₁] at h₁
      obtain identity := alternating_block h₀ h₁
      rw [show 2*(j+1) = 2*j+1+1 by omega, Nat.pow_succ, Nat.mul_assoc, identity,
        Nat.mul_left_comm, ih (by omega), Nat.pow_succ', Nat.mul_assoc]
  have cop := (show Nat.Coprime 64 81 by decide).pow k k
  exact cop.dvd_of_dvd_mul_left ⟨_, (transport k (Nat.le_refl _)).symm⟩

/-- Exactly k transitions with label 0. -/
def ZeroRun : Nat → Nat → Nat → Prop
  | 0, x, z => x = z
  | k+1, x, z => ∃ y, 8*y = 9*x ∧ ZeroRun k y z

private theorem zeroRun_equation {k x z : Nat} (h : ZeroRun k x z) :
    8^k * z = 9^k * x := by
  induction k generalizing x with
  | zero => simpa [ZeroRun] using h.symm
  | succ k ih =>
    obtain ⟨y, step, tail⟩ := h
    calc
      8^(k+1) * z = 8 * (8^k * z) := by rw [Nat.pow_succ']; ac_rfl
      _ = 8 * (9^k * y) := by rw [ih tail]
      _ = 9^k * (8 * y) := by ac_rfl
      _ = 9^(k+1) * x := by rw [step, Nat.pow_succ]; ac_rfl

theorem zeroRun_iff (k x z : Nat) :
    ZeroRun k x z ↔ ∃ a, x = 8^k*a ∧ z = 9^k*a := by
  constructor
  · intro h
    have eq := zeroRun_equation h
    have cp : (8^k).Coprime (9^k) :=
      (show Nat.Coprime 8 9 by decide).pow k k
    obtain ⟨a, ha⟩ := cp.dvd_of_dvd_mul_left (⟨z, eq.symm⟩ : 8^k ∣ 9^k*x)
    refine ⟨a, ha, Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 8) (n := k)) ?_⟩
    calc 8^k * z = 9^k * x := eq
         _ = 8^k * (9^k * a) := by rw [ha]; ac_rfl
  · rintro ⟨a, rfl, rfl⟩
    induction k generalizing a with
    | zero => simp [ZeroRun]
    | succ k ih =>
      refine ⟨8^k*(9*a), ?_, ?_⟩
      · rw [Nat.pow_succ]; ac_rfl
      · simpa only [Nat.pow_succ, Nat.mul_assoc] using (ih (9*a))

/-- A label 1 at w, followed by exactly k zeros, arriving at the next
state z that emits label 1. Such a block in a no-adjacent-1 path has k ≥ 1. -/
def OneWindow (k w z : Nat) : Prop :=
  (∃ y, 8*y = 9*w+1 ∧ ZeroRun k y z) ∧ z%8 = 7

private theorem nine_pow_mod_eight (k : Nat) : 9^k % 8 = 1 := by
  rw [Nat.pow_mod]
  simp [show 9%8 = 1 by decide]

theorem oneWindow_iff (k w z : Nat) :
    OneWindow k w z ↔ ∃ a, 9*w+1 = 8^(k+1)*a ∧ z = 9^k*a ∧ a%8 = 7 := by
  constructor
  · rintro ⟨⟨y, step, run⟩, last⟩
    obtain ⟨a, hy, hz⟩ := (zeroRun_iff k y z).1 run
    refine ⟨a, ?_, hz, ?_⟩
    · rw [← step, hy, Nat.pow_succ']; ac_rfl
    · simpa [hz, Nat.mul_mod (9^k) a 8, nine_pow_mod_eight] using last
  · rintro ⟨a, hw, hz, ha⟩
    constructor
    · refine ⟨8^k*a, ?_, (zeroRun_iff k _ _).2 ⟨a,rfl,hz⟩⟩
      rw [hw, Nat.pow_succ']; ac_rfl
    · simp [hz, Nat.mul_mod (9^k) a 8, nine_pow_mod_eight, ha]

/-- The valuations at both ends agree on the length of each block:
v₂(9w+1)=3(k+1) and v₃(z)=2k, stated by exact divisibility. -/
theorem oneWindow_exact_divisibility {k w z : Nat} (run : OneWindow k w z) :
    (8^(k+1) ∣ 9*w+1) ∧ ¬(8^(k+1)*2 ∣ 9*w+1) ∧
    (9^k ∣ z) ∧ ¬(9^k*3 ∣ z) := by
  obtain ⟨a, hw, hz, ha⟩ := (oneWindow_iff k w z).1 run
  have odd : ¬2 ∣ a := by omega
  have unit3 : ¬3 ∣ a := by
    intro d
    have bad : 3 ∣ 9*w+1 := by rw [hw]; exact Nat.dvd_trans d (Nat.dvd_mul_left ..)
    omega
  rw [hw,hz]
  exact ⟨⟨a,rfl⟩, fun d => odd ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).1 d),
         ⟨a,rfl⟩, fun d => unit3 ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))).1 d)⟩

/-- Any interior isolated 1 in a no-adjacent-1 trajectory has one fixed
residue at its boundary. The three equations are the labels 0,1,0. -/
theorem isolated_one_residue (v w x y : Nat)
    (previous : 8*w = 9*v) (one : 8*x = 9*w+1) (next : 8*y = 9*x) :
    w % 576 = 135 := by
  omega

/-- The label restriction at every pair of neighboring indices inside a path. -/
def NoAdjacent (e : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i+1 < n → e i + e (i+1) ≤ 1

theorem zeroRun_of_path {w e : Nat → Nat} {n : Nat}
    (path : CollatzBalancedPairs.Path w e n) (i k : Nat)
    (inside : i+k ≤ n) (zeros : ∀ j < k, e (i+j) = 0) :
    ZeroRun k (w i) (w (i+k)) := by
  induction k generalizing i with
  | zero => simp [ZeroRun]
  | succ k ih =>
    have link := path.link i (by omega)
    have ei : e i = 0 := by simpa using zeros 0 (by omega)
    refine ⟨w (i+1), by omega, ?_⟩
    rw [show i+(k+1) = i+1+k by omega]
    apply ih (i+1) (by omega)
    intro j hj
    rw [show i+1+j = i+(j+1) by omega]
    exact zeros (j+1) (by omega)

/-- Extract the complete window directly from the repository's aligned-pair path. -/
theorem oneWindow_of_path {w e : Nat → Nat} {n i k : Nat}
    (path : CollatzBalancedPairs.Path w e n) (inside : i+1+k < n)
    (first : e i = 1) (zeros : ∀ j < k, e (i+1+j) = 0)
    (last : e (i+1+k) = 1) : OneWindow k (w i) (w (i+1+k)) := by
  have headLink := path.link i (by omega)
  have lastLink := path.link (i+1+k) inside
  exact ⟨⟨w (i+1), by omega, zeroRun_of_path path (i+1) k (by omega) zeros⟩, by omega⟩

/-- Consecutive states can be added to produce a second aligned path: the
new labels are sums of neighbors, still Boolean by the no-adjacency condition. -/
theorem adjacentSum_path {w e : Nat → Nat} {n : Nat}
    (path : CollatzBalancedPairs.Path w e (n+1)) (guard : NoAdjacent e (n+1)) :
    CollatzBalancedPairs.Path (fun i => w i + w (i+1))
      (fun i => e i + e (i+1)) n := by
  constructor
  · have := path.start
    omega
  · intro i hi
    exact guard i (by omega)
  · intro i hi
    have := path.link i (by omega)
    have := path.link (i+1) (by omega)
    omega

/-- For the adjacent-sum path, the residue modulo 17 stores the source bit. -/
def InSumClasses (s : Nat) : Prop := s % 17 = 0 ∨ s % 17 = 15

def sourceBit (s : Nat) := (8*s) % 17
def sourceState (s : Nat) := (8*s) / 17

private theorem encode_sum {w v e : Nat} (bit : e ≤ 1) (link : 8*v = 9*w+e) :
    InSumClasses (w+v) ∧ sourceState (w+v) = w ∧ sourceBit (w+v) = e := by
  unfold InSumClasses sourceState sourceBit
  by_cases he : e = 0
  · have eq : w+v = 17*(v-w) := by omega
    refine ⟨Or.inl ?_, by omega, by omega⟩
    rw [eq, Nat.mul_mod_right]
  · have eq : w+v = 17*(v-w-1)+15 := by omega
    refine ⟨Or.inr ?_, by omega, by omega⟩
    rw [eq, Nat.mul_add_mod]

private theorem decode_bit {s : Nat} (hs : InSumClasses s) : sourceBit s ≤ 1 := by
  unfold InSumClasses at hs
  unfold sourceBit
  omega

private theorem decode_start {s : Nat} (hs : InSumClasses s) (start : 3 ≤ s) :
    3 ≤ sourceState s := by
  unfold InSumClasses at hs
  unfold sourceState
  omega

private theorem decode_step {s t f : Nat} (src : InSumClasses s) (dst : InSumClasses t)
    (bit : f ≤ 1) (link : 8*t = 9*s+f) :
    f = sourceBit s + sourceBit t ∧
    8*sourceState t = 9*sourceState s + sourceBit s ∧
    s = sourceState s + sourceState t := by
  have bs := decode_bit src
  have bt := decode_bit dst
  unfold sourceBit sourceState at *
  omega

/-- A length-n ordinary path in the two residue classes corresponds exactly
to the adjacent sums of a length-(n+1) path with no adjacent ones. The
extra source state at the right edge is recovered from the final sum. -/
theorem sumClasses_iff {s f : Nat → Nat} {n : Nat} :
    (CollatzBalancedPairs.Path s f n ∧ (∀ i ≤ n, InSumClasses (s i))) ↔
      ∃ w e : Nat → Nat, CollatzBalancedPairs.Path w e (n+1) ∧ NoAdjacent e (n+1) ∧
        (∀ i ≤ n, s i = w i + w (i+1)) ∧ (∀ i < n, f i = e i + e (i+1)) := by
  constructor
  · rintro ⟨path, stays⟩
    let w := fun i => if i ≤ n then sourceState (s i) else s n - sourceState (s n)
    let e := fun i => sourceBit (s i)
    have inner (i : Nat) (hi : i<n) :=
      decode_step (stays i (by omega)) (stays (i+1) (by omega)) (path.bit i hi) (path.link i hi)
    refine ⟨w, e, ?_, ?_, ?_, ?_⟩
    · constructor
      · simpa [w] using decode_start (stays 0 (by omega)) path.start
      · intro i hi
        exact decode_bit (stays i (by omega))
      · intro i hi
        by_cases h : i<n
        · simpa [w, e, show i ≤ n by omega, show i+1 ≤ n by omega] using (inner i h).2.1
        · have eq : i = n := by omega
          subst i
          simp [w, e, sourceState, sourceBit, show ¬ n+1 ≤ n by omega]
          omega
    · intro i hi
      have h : i < n := by omega
      change sourceBit (s i) + sourceBit (s (i+1)) ≤ 1
      rw [← (inner i h).1]
      exact path.bit i h
    · intro i hi
      by_cases h : i<n
      · simpa [w, hi, show i+1 ≤ n by omega] using (inner i h).2.2
      · have eq : i = n := by omega
        subst i
        simp [w, sourceState, show ¬ n+1 ≤ n by omega]
        omega
    · intro i hi
      exact (inner i hi).1
  · rintro ⟨w, e, path, guard, sums, labels⟩
    have paired := adjacentSum_path path guard
    constructor
    · constructor
      · rw [sums 0 (by omega)]
        exact paired.start
      · intro i hi
        rw [labels i hi]
        exact paired.bit i hi
      · intro i hi
        rw [sums (i+1) (by omega), sums i (by omega), labels i hi]
        exact paired.link i hi
    · intro i hi
      rw [sums i hi]
      exact (encode_sum (path.bit _ (by omega)) (path.link _ (by omega))).1

/-- Both consecutive states lie in the sum classes exactly on three
residues of the input, once an ordinary aligned step is fixed. -/
theorem sumStepClasses {s t f : Nat} (bit : f ≤ 1) (link : 8*t = 9*s+f) :
    (InSumClasses s ∧ InSumClasses t) ↔
      s % 136 = 0 ∨ s % 136 = 15 ∨ s % 136 = 119 := by
  unfold InSumClasses
  omega

/-- The inverse on infinite paths uses one fixed source, reconstructed
pointwise. The choice of the source does not depend on a finite horizon. -/
theorem infinite_sumClasses_iff {s f : Nat → Nat}
    (path : ∀ n, CollatzBalancedPairs.Path s f n) :
    (∀ i, InSumClasses (s i)) ↔
      ∃ w e : Nat → Nat, (∀ n, CollatzBalancedPairs.Path w e n) ∧
        (∀ n, NoAdjacent e n) ∧ (∀ i, s i = w i + w (i+1)) ∧
        (∀ i, f i = e i + e (i+1)) := by
  constructor
  · intro stays
    have localStep (i : Nat) :=
      decode_step (stays i) (stays (i+1))
        ((path (i+1)).bit i (by omega)) ((path (i+1)).link i (by omega))
    refine ⟨fun i => sourceState (s i), fun i => sourceBit (s i), ?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨decode_start (stays 0) (path 0).start, fun i _ => decode_bit (stays i),
        fun i _ => (localStep i).2.1⟩
    · intro n i hi
      change sourceBit (s i) + sourceBit (s (i+1)) ≤ 1
      rw [← (localStep i).1]
      exact (path n).bit i (by omega)
    · exact fun i => (localStep i).2.2
    · exact fun i => (localStep i).1
  · rintro ⟨w, e, source, _, sums, _⟩ i
    rw [sums i]
    exact (encode_sum ((source (i+1)).bit i (by omega))
      ((source (i+1)).link i (by omega))).1

end CollatzPairNo11
