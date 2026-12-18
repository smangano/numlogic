import SmallMachineSwitch

/-!
# Separating the rational orbit and the carry switch

Write the integer input as x = (a + q*h)/d, where a/d is the rational
point, q the cutoff, and h a nonnegative integer. Once q > 3*a+d,
neither the incoming carry nor the high word depends on q. For even q
and odd d the parity of x is the parity of a. A doubled recurrence on h
therefore tests the switched step exactly, without division by two.
-/

namespace SmallMachineLift
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineSwitch

variable {d q a b h j x : Nat}

/-- The carry contributed by the fractional part of h/d. -/
def carryCode (d h : Nat) : State :=
  if 3*(h%d) < d then 0 else if 3*(h%d) < 2*d then 1 else 2

def correction (d h : Nat) : Nat := mask true (carryCode d h) (h/d)

/-- Twice the numerator of the next rational point, keeping denominator d. -/
def numTwice (d a : Nat) : Nat := if a%2 = 0 then a else 3*a+d

/-- Twice the required coefficient at the next step. -/
def slopeTwice (d a h : Nat) : Nat :=
  if a%2 = 0 then h else 3*h+2*d*correction d h

theorem carryCode_val (hd : 0 < d) : (carryCode d h).val = 3*(h%d)/d := by
  have := Nat.mod_lt h hd
  unfold carryCode
  split
  · exact (Nat.div_eq_of_lt_le (k := 0) (by omega) (by omega)).symm
  split
  · exact (Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)).symm
  · exact (Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)).symm

/-- An additive perturbation smaller than q cannot cross an integral
threshold in the scaled coordinate. -/
private theorem compare {u y z : Nat} (hd : 0 < d) (small : u < q)
    (eq : d*y = u+q*z) (m : Nat) : y < m*q ↔ z < m*d := by
  have swap : d*(m*q) = q*(m*d) := by ac_rfl
  constructor
  · intro lt
    have l := Nat.mul_lt_mul_of_pos_left lt hd
    rw [eq,swap] at l
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l)
  · intro lt
    have l := Nat.mul_le_mul_left q lt
    rw [Nat.mul_succ] at l
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [eq, swap]
    omega

theorem high (hd : 0 < d) (small : a < q) (hx : d*x = a+q*h) :
    x/q = h/d ∧ d*(x%q) = a + q*(h%d) := by
  have hq : 0 < q := by omega
  have less (m : Nat) : x/q < m ↔ h/d < m := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.div_lt_iff_lt_mul hd]
    exact compare hd small hx m
  have same : x/q = h/d := by
    have := less (x/q)
    have := less (h/d)
    omega
  refine ⟨same, ?_⟩
  have h1 := congrArg (d * ·) (Nat.mod_add_div x q)
  have h2 := congrArg (q * ·) (Nat.mod_add_div h d)
  simp only [Nat.mul_add, same, Nat.mul_left_comm d q] at h1 h2
  omega

theorem mask_eq (hd : 0 < d) (large : 3*a+d < q) (hx : d*x = a+q*h) :
    mask true (carry q x) (x/q) = correction d h := by
  obtain ⟨div, rem⟩ := high hd (by omega) hx
  have eq : d*(3*(x%q)+1) = (3*a+d)+q*(3*(h%d)) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm d 3, rem, Nat.mul_add,
      Nat.mul_left_comm q 3]
    omega
  have c1 := compare hd large eq 1
  have c2 := compare hd large eq 2
  simp only [Nat.one_mul] at c1
  simp only [carry, correction, carryCode, div, c1, c2]

theorem parity (hd : d%2 = 1) (hq : q%2 = 0) (hx : d*x = a+q*h) :
    x%2 = a%2 := by
  have e := congrArg (· % 2) hx
  simp only [Nat.add_mod, Nat.mul_mod, hd, hq, Nat.zero_mul, Nat.one_mul,
    Nat.mod_mod, Nat.zero_mod, Nat.add_zero] at e
  exact e

theorem doubled (hd : d%2 = 1) (hq : q%2 = 0) (large : 3*a+d < q)
    (hx : d*x = a+q*h) :
    2*(d*step q x) = numTwice d a + q*slopeTwice d a h := by
  have hp := parity hd hq hx
  rw [Nat.mul_left_comm 2 d]
  unfold numTwice slopeTwice
  split
  · rw [even_step _ (by omega), show 2*(x/2) = x by omega, hx]
  · rw [odd_step _ (by omega), mask_eq (by omega) large hx,
      Nat.mul_add, show 2*((3*x+1)/2) = 3*x+1 by omega, Nat.mul_add,
      Nat.mul_add d, Nat.mul_one, Nat.mul_left_comm d 3, hx, Nat.mul_add,
      Nat.mul_add q, Nat.mul_left_comm q 3]
    have eq : d*(2*(q*correction d h)) = q*(2*d*correction d h) := by ac_rfl
    omega

/-- Necessary and sufficient one-step test at every sufficiently large even cutoff. -/
theorem step_iff (hd : d%2 = 1) (hq : q%2 = 0) (large : 3*a+d < q)
    (hx : d*x = a+q*h) (ha : 2*b = numTwice d a) :
    d*step q x = b+q*j ↔ 2*j = slopeTwice d a h := by
  have eq := doubled hd hq large hx
  rw [← ha] at eq
  constructor
  · intro ht
    rw [ht, Nat.mul_add, Nat.mul_left_comm 2 q] at eq
    exact Nat.mul_left_cancel (n := q) (by omega) (Nat.add_left_cancel eq)
  · intro ht
    rw [← ht, Nat.mul_left_comm q 2] at eq
    omega

/-! ## Necessity of the low-bit congruences

On a periodic orbit matching the parities, the congruence modulo q
is automatic. Pull the trivial congruence modulo 1 backwards around
the orbit, gaining one bit at every iteration.
-/

variable {k p : Nat} {A : Nat → Nat}

/-- Numerators of a positive rational cycle with odd denominator d.
The list is indexed from zero with its first point repeated at p. -/
structure RationalCycle (d p : Nat) (A : Nat → Nat) : Prop where
  odd : d%2 = 1
  length : 0 < p
  closed : A p = A 0
  positive : ∀ i < p, 0 < A i
  next : ∀ i < p, 2*A (i+1) = numTwice d (A i)

/-- A positive integer seed returning after p steps with the prescribed
parities. Its least period can be shorter if the parity word repeats. -/
def Follows (q p : Nat) (A : Nat → Nat) (x : Nat) : Prop :=
  0 < x ∧ Nat.repeat (step q) p x = x ∧
    ∀ i < p, Nat.repeat (step q) i x % 2 = A i % 2

def Realized (q p : Nat) (A : Nat → Nat) : Prop := ∃ x, Follows q p A x

/-- All tests except the initial divisibility are independent of q. -/
def Certificate (q d p : Nat) (A : Nat → Nat) : Prop :=
  ∃ H : Nat → Nat, H p = H 0 ∧ d ∣ A 0 + q*H 0 ∧
    ∀ i < p, 2*H (i+1) = slopeTwice d (A i) (H i)

private theorem cancel_mod_le {u v n m : Nat} (cp : n.Coprime m) (le : v ≤ u)
    (e : (m*u) % n = (m*v) % n) : u % n = v % n := by
  obtain ⟨r,s,rs⟩ := Nat.mod_eq_mod_iff.mp e
  have div : n ∣ m*(u-v) := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_left n r)).mp
    rw [Nat.mul_sub, show m*u - m*v + r*n = s*n by
      have := Nat.mul_le_mul_left m le
      omega]
    exact Nat.dvd_mul_left _ _
  obtain ⟨t,ht⟩ := cp.dvd_of_dvd_mul_left div
  rw [show u = v+n*t by omega, Nat.add_mul_mod_self_left]

private theorem cancel_mod {u v n m : Nat} (cp : n.Coprime m)
    (e : (m*u) % n = (m*v) % n) : u % n = v % n := by
  rcases Nat.le_total v u with h|h
  · exact cancel_mod_le cp h e
  · exact (cancel_mod_le cp h e.symm).symm

/-- Pulling one congruence back through a matched parity step. -/
theorem backward (bound : j+1 ≤ k) (hp : x%2 = a%2)
    (ha : 2*b = numTwice d a)
    (hy : (d*step (2^k) x) % (2^j) = b % (2^j)) :
    (d*x) % (2^(j+1)) = a % (2^(j+1)) := by
  have he : (2*(d*step (2^k) x)) % (2^(j+1)) = (2*b) % (2^(j+1)) := by
    rw [Nat.pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hy]
  rw [Nat.mul_left_comm 2 d, ha, numTwice] at he
  split at he
  · rw [even_step _ (by omega), show 2*(x/2) = x by omega] at he
    exact he
  · rw [odd_step _ (by omega), Nat.mul_add, show 2*((3*x+1)/2) = 3*x+1 by omega,
      Nat.mul_add, Nat.mul_add d, Nat.mul_one, Nat.mul_left_comm d 3,
      Nat.mul_left_comm 2 (2^k), Nat.mul_left_comm d (2^k)] at he
    obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 2 bound
    rw [ht, Nat.mul_assoc (2^(j+1)) t, Nat.add_mul_mod_self_left] at he
    obtain ⟨r,s,rs⟩ := Nat.mod_eq_mod_iff.mp he
    apply cancel_mod (m := 3) (Nat.Coprime.pow_left _ (by decide))
    exact Nat.mod_eq_mod_iff.mpr ⟨r,s,by omega⟩

theorem congruent (c : RationalCycle d p A)
    (closed : Nat.repeat (step (2^k)) p x = x)
    (same : ∀ i < p, Nat.repeat (step (2^k)) i x % 2 = A i % 2) :
    ∀ i < p, (d*Nat.repeat (step (2^k)) i x) % (2^k) = A i % (2^k) := by
  suffices ∀ j ≤ k, ∀ i < p,
      (d*Nat.repeat (step (2^k)) i x) % (2^j) = A i % (2^j) from
    this k (Nat.le_refl _)
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    intro bound i hi
    apply backward bound (same i hi) (c.next i hi)
    rw [show step (2^k) (Nat.repeat (step (2^k)) i x) = Nat.repeat (step (2^k)) (i+1) x from rfl]
    by_cases before : i+1 < p
    · exact ih (by omega) (i+1) before
    · rw [show i+1 = p by omega, closed, c.closed]
      exact ih (by omega) 0 c.length

/-! ## Equivalence for complete cycles -/

theorem follows_of_coefficients (c : RationalCycle d p A) (hq : q%2 = 0)
    (large : ∀ i < p, 3*A i+d < q) {H : Nat → Nat} (hloop : H p = H 0)
    (hs : ∀ i < p, 2*H (i+1) = slopeTwice d (A i) (H i))
    (hx : d*x = A 0+q*H 0) : Follows q p A x := by
  have dx (i : Nat) (hi : i ≤ p) :
      d*Nat.repeat (step q) i x = A i+q*H i := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      exact (step_iff c.odd hq (large i hi) (ih (by omega)) (c.next i hi)).mpr (hs i hi)
  have hd : 0 < d := by have := c.odd; omega
  refine ⟨?_, ?_, fun i hi => parity c.odd hq (dx i (Nat.le_of_lt hi))⟩
  · have := c.positive 0 c.length
    by_cases hz : x = 0
    · rw [hz, Nat.mul_zero] at hx
      omega
    · omega
  · apply Nat.mul_left_cancel hd
    rw [dx p (Nat.le_refl _), c.closed, hloop, hx]

theorem realize (c : RationalCycle d p A) (hq : q%2 = 0)
    (large : ∀ i < p, 3*A i+d < q) (cert : Certificate q d p A) :
    Realized q p A := by
  obtain ⟨H, hloop, ⟨x,hx⟩, hs⟩ := cert
  exact ⟨x, follows_of_coefficients c hq large hloop hs hx.symm⟩

theorem certificate (c : RationalCycle d p A) (hk : 0 < k)
    (large : ∀ i < p, 3*A i+d < 2^k) (orbit : Realized (2^k) p A) :
    Certificate (2^k) d p A := by
  obtain ⟨x, _, hloop, hs⟩ := orbit
  let y (i : Nat) := Nat.repeat (step (2^k)) i x
  let H (i : Nat) := d*y i / (2^k)
  have hq := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)
  rw [Nat.pow_one] at hq
  have dx (i : Nat) (hi : i < p) : d*y i = A i + 2^k*H i := by
    have e : d*y i % 2^k = A i % 2^k := congruent c hloop hs i hi
    rw [Nat.mod_eq_of_lt (show A i < 2^k by have := large i hi; omega)] at e
    exact (e ▸ Nat.mod_add_div (d*y i) (2^k) : A i + 2^k*H i = d*y i).symm
  have loop : H p = H 0 := by unfold H y; rw [hloop]; rfl
  refine ⟨H, loop, ⟨x,(dx 0 c.length).symm⟩, ?_⟩
  intro i hi
  apply (step_iff c.odd hq (large i hi) (dx i hi) (c.next i hi)).mp
  change d*y (i+1) = A (i+1) + 2^k*H (i+1)
  by_cases before : i+1 < p
  · exact dx (i+1) before
  · rw [show i+1 = p by omega, c.closed, loop, show y p = y 0 from hloop]
    exact dx 0 c.length

/-- For every sufficiently high switch the coefficient test is exact. -/
theorem criterion (c : RationalCycle d p A) (hk : 0 < k)
    (large : ∀ i < p, 3*A i+d < 2^k) :
    Realized (2^k) p A ↔ Certificate (2^k) d p A := by
  have hq := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)
  rw [Nat.pow_one] at hq
  exact ⟨certificate c hk large, realize c hq large⟩

/-! ## Cutoffs form an eventually periodic set -/

theorem certificate_transfer {r : Nat} (eq : q % d = r % d) :
    Certificate q d p A ↔ Certificate r d p A := by
  have hs (v : Nat) : d ∣ A 0 + q*v ↔ d ∣ A 0 + r*v := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.add_mod (A 0) (r*v), Nat.mul_mod q v, Nat.mul_mod r v, eq]
  simp only [Certificate, hs]

private theorem collision (n : Nat) (f : Nat → Nat) (bound : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := bound 0 (by omega); omega
  | succ n ih =>
    by_cases dup : ∃ i ≤ n, f i = f (n+1)
    · obtain ⟨i, hi, e⟩ := dup
      exact ⟨i, n+1, by omega, Nat.le_refl _, e⟩
    have avoid (i : Nat) (hi : i ≤ n) : f i ≠ f (n+1) :=
      fun e => dup ⟨i,hi,e⟩
    let g (i : Nat) := if f i < f (n+1) then f i else f i - 1
    have hg (i : Nat) (hi : i ≤ n) : g i < n := by
      have := bound i (by omega)
      have := bound (n+1) (by omega)
      have := avoid i hi
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,le,e⟩ := ih g hg
    refine ⟨i,j,lt, by omega, ?_⟩
    have := avoid i (by omega)
    have := avoid j le
    unfold g at e
    split at e <;> split at e <;> omega

theorem period_exists (hd : d%2 = 1) : ∃ l : Nat, 0 < l ∧ l ≤ d ∧ 2^l % d = 1 % d := by
  obtain ⟨i,j,lt,le,e⟩ := collision d (fun t => 2^t % d) (fun t _ => Nat.mod_lt _ (by omega))
  have cp : d.Coprime 2 := by
    rw [Nat.coprime_comm]
    unfold Nat.Coprime
    rw [Nat.gcd_rec,hd,Nat.gcd_one_left]
  refine ⟨j-i, by omega, by omega, ?_⟩
  apply cancel_mod (cp.pow_right i)
  rw [Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  exact e.symm

theorem same_residue {l : Nat} (period : 2^l % d = 1 % d) (t : Nat) :
    2^(k+l*t) % d = 2^k % d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, Nat.mul_mod, period,
      ← Nat.mul_mod, Nat.mul_one, ih]

theorem certificate_period {l : Nat} (period : 2^l % d = 1 % d) (t : Nat) :
    Certificate (2^(k+l*t)) d p A ↔ Certificate (2^k) d p A :=
  certificate_transfer (same_residue period t)

/-- The entire set of lifts repeats in exponent classes beyond the threshold. -/
theorem periodic (c : RationalCycle d p A) (hk : 0 < k)
    (large : ∀ i < p, 3*A i+d < 2^k) {l : Nat} (period : 2^l % d = 1 % d) (t : Nat) :
    Realized (2^(k+l*t)) p A ↔ Realized (2^k) p A := by
  have larger (i : Nat) (hi : i < p) : 3*A i+d < 2^(k+l*t) :=
    Nat.lt_of_lt_of_le (large _ hi) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [criterion c (by omega) larger, criterion c hk large, certificate_period period]

private theorem threshold (A : Nat → Nat) (d p : Nat) :
    ∃ B, ∀ i < p, 3*A i+d ≤ B := by
  induction p with
  | zero => exact ⟨0, by intros; omega⟩
  | succ p ih =>
    obtain ⟨B, prev⟩ := ih
    refine ⟨B + (3*A p+d), ?_⟩
    intro i hi
    by_cases lt : i < p
    · have := prev i lt; omega
    · rw [show i = p by omega]; omega

/-- A single certificate, even at a small formal residue 2^r, suffices
for all sufficiently large exponents in that same residue class. -/
theorem infinitely_many_iff (c : RationalCycle d p A) :
    (∀ n, ∃ k ≥ n, Realized (2^k) p A) ↔ ∃ r < d, Certificate (2^r) d p A := by
  obtain ⟨B, cap⟩ := threshold A d p
  obtain ⟨l, hl, le, period⟩ := period_exists c.odd
  have large (k : Nat) (hk : B ≤ k) (i : Nat) (hi : i < p) : 3*A i+d < 2^k :=
    Nat.lt_of_le_of_lt (Nat.le_trans (cap i hi) hk) Nat.lt_two_pow_self
  constructor
  · intro many
    obtain ⟨k, hk, hit⟩ := many (B+1)
    have cert := certificate c (by omega) (large k (by omega)) hit
    refine ⟨k%l, Nat.lt_of_lt_of_le (Nat.mod_lt _ hl) le, ?_⟩
    apply (certificate_period period (k/l)).mp
    rw [Nat.mod_add_div]
    exact cert
  · rintro ⟨r, _, cert⟩ n
    let t := B+n+1
    have bound : t ≤ l*t := Nat.le_mul_of_pos_left t hl
    refine ⟨r+l*t, by unfold t at *; omega, ?_⟩
    apply (criterion c (by unfold t at *; omega) (large _ (by unfold t at *; omega))).mpr
    exact (certificate_period period t).mpr cert

/-! ## Certified examples -/

/-- Use the same coefficients along a whole progression and expose the
integer seed explicitly. -/
theorem progression (c : RationalCycle d p A) (hk : 0 < k)
    (large : ∀ i < p, 3*A i+d < 2^k) {H : Nat → Nat} (hloop : H p = H 0)
    (hs : ∀ i < p, 2*H (i+1) = slopeTwice d (A i) (H i))
    (div : d ∣ A 0 + 2^k*H 0) {l : Nat} (period : 2^l % d = 1 % d) (t : Nat) :
    Follows (2^(k+l*t)) p A ((A 0 + 2^(k+l*t)*H 0)/d) := by
  have larger (i : Nat) (hi : i < p) : 3*A i+d < 2^(k+l*t) :=
    Nat.lt_of_lt_of_le (large _ hi) (Nat.pow_le_pow_right (by decide) (by omega))
  have hq := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ k+l*t by omega))
  rw [Nat.pow_one] at hq
  apply follows_of_coefficients c hq larger hloop hs
  apply Nat.mul_div_cancel'
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, same_residue period t,
    ← Nat.mul_mod, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd div

def sevenNum (i : Nat) := [73,133,223,358,179,292,146,73].getD i 0

def sevenSlope (i : Nat) := [24,36,54,128,64,96,48,24].getD i 0

theorem seven_cycle : RationalCycle 47 7 sevenNum := by
  constructor <;> decide +kernel

/-- The first cutoff is below the uniform threshold. Verify it directly,
then apply the coefficient theorem at all higher cutoffs. -/
theorem seven_lifts (t : Nat) :
    Follows (2^(9+23*t)) 7 sevenNum ((73 + 2^(9+23*t)*24)/47) := by
  cases t with
  | zero => unfold Follows; decide +kernel
  | succ t =>
    rw [show 9+23*(t+1) = 32+23*t by omega]
    exact progression (k := 32) (l := 23) (H := sevenSlope) seven_cycle
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) t

def eightNum (i : Nat) := [13,37,73,127,208,104,52,26,13].getD i 0

def eightSlope (i : Nat) := [5692,9728,23552,36448,91072,45536,22768,11384,5692].getD i 0

theorem eight_cycle : RationalCycle 35 8 eightNum := by
  constructor <;> decide +kernel

/-- Four odd readings followed by four even readings. This cycle stays
entirely above the cutoff. -/
theorem eight_lifts (t : Nat) :
    Follows (2^(12+12*t)) 8 eightNum ((13 + 2^(12+12*t)*5692)/35) := by
  exact progression (k := 12) (l := 12) (H := eightSlope) eight_cycle
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) t

theorem eight_above (t : Nat) :
    let Q := 2^(12+12*t)
    ∀ i < 8, Q ≤ Nat.repeat (step Q) i ((13+Q*5692)/35) := by
  intro Q
  let y (i : Nat) := Nat.repeat (step Q) i ((13+Q*5692)/35)
  have scaled (i : Nat) : 128*Q ≤ 2^i*y i := by
    induction i with
    | zero =>
      change 128*Q ≤ 1*((13+Q*5692)/35)
      omega
    | succ i ih =>
      have two : y i ≤ 2*y (i+1) := by
        change y i ≤ 2*step Q (y i)
        unfold step
        split <;> omega
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans ih (Nat.mul_le_mul_left _ two)
  intro i hi
  have le : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) (show i ≤ 7 by omega)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (scaled i) (Nat.mul_le_mul_right _ le))
    (by decide)

end SmallMachineLift
