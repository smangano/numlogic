import CollatzBalancedPairs

/-! The integer part of the nearest-integer correspondence for aligned pairs.
A boundary state w and its outgoing pair label e are jointly encoded by a
rounded integer k and a sign σ. The centered state is z = 2w+1 = 16k+σ. -/

namespace CollatzNearestInteger

open CollatzBalancedPairs

/-- The nearest-integer coordinate is the quotient of w+e by eight. -/
def quotient (w e : Nat) : Int := ((w : Int) + e) / 8

def sign (e : Nat) : Int := 1 - 2*(e : Int)

/-- A legal row suffices for exact divisibility in the quotient formula. -/
theorem row_coordinates {w v e : Nat} (bit : e ≤ 1) (row : 8*v = 9*w+e) :
    (sign e = 1 ∨ sign e = -1) ∧ 2*(w : Int)+1 = 16*quotient w e+sign e ∧
      8*(2*(v : Int)+1) = 9*(2*(w : Int)+1)-sign e := by
  unfold sign quotient
  omega

/-- The integer defect in the rounded coordinates is half the change in
the sign. The ordinary starting seed ensures that the first quotient is positive. -/
theorem to_signed {w e : Nat → Nat} (path : ∀ n, Path w e n) :
    ∃ k σ : Nat → Int, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i, 2*(w i : Int)+1 = 16*k i+σ i) ∧
    (∀ i, σ i = 1-2*(e i : Int)) ∧
      (∀ i, 2*(8*k (i+1)-9*k i) = σ i-σ (i+1)) ∧ 0 < k 0 := by
  have coords (i : Nat) := row_coordinates ((path (i+1)).bit i (by omega))
    ((path (i+1)).link i (by omega))
  refine ⟨fun i => quotient (w i) (e i), fun i => sign (e i),
    fun i => (coords i).1, fun i => (coords i).2.1, fun _ => rfl, ?_, ?_⟩
  · intro i
    have := (coords i).2
    have := (coords (i+1)).2.1
    dsimp only
    omega
  · have := (coords 0).2.1
    have := (coords 0).1
    have := (path 0).start
    dsimp only
    omega

/-- In a signed integer itinerary, positivity of a rounded coordinate
persists from that time onward; no sign nondegeneracy is needed. -/
theorem positive_tail {k σ : Nat → Int} (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2*(8*k (i+1)-9*k i) = σ i-σ (i+1))
    {t : Nat} (pos : 0 < k t) : ∀ j, 0 < k (t+j) := by
  intro j
  induction j with
  | zero => simpa using pos
  | succ j ih =>
    have := link (t+j)
    have := unit (t+j)
    have := unit (t+j+1)
    change 0 < k (t+j+1)
    omega

/-- Decoding at a positive rounded coordinate gives genuine natural
states. The equalities specify the exact tail and its labels. -/
theorem decode_tail {k σ : Nat → Int} (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2*(8*k (i+1)-9*k i) = σ i-σ (i+1))
    {t : Nat} (pos : 0 < k t) :
    ∃ w e : Nat → Nat, (∀ n, Path w e n) ∧
      (∀ j, 2*(w j : Int)+1 = 16*k (t+j)+σ (t+j)) ∧
      (∀ j, σ (t+j) = 1-2*(e j : Int)) := by
  let e := fun j => if σ (t+j) = 1 then 0 else 1
  let w := fun j => (8*k (t+j) - (e j : Int)).toNat
  have bits (j : Nat) : e j ≤ 1 := by dsimp [e]; split <;> decide
  have signs (j : Nat) : σ (t+j) = 1-2*(e j : Int) := by
    rcases unit (t+j) with s | s <;> simp [e,s]
  have values (j : Nat) : (w j : Int) = 8*k (t+j) - (e j : Int) := by
    have := positive_tail unit link pos j
    have := bits j
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨w, e, ?_, ?_, signs⟩
  · intro n
    refine ⟨?_, fun i _ => bits i, ?_⟩
    · have v := values 0
      simp only [Nat.add_zero] at v
      have := bits 0
      omega
    · intro i _
      have step := link (t+i)
      have x := values i
      have y := values (i+1)
      have s := signs i
      have s' := signs (i+1)
      change (w (i+1) : Int) = 8*k (t+i+1) - (e (i+1) : Int) at y
      change σ (t+i+1) = 1-2*(e (i+1) : Int) at s'
      omega
  · intro j
    have := signs j
    have := values j
    omega

/-- A positive initial rounded coordinate recovers the original clock,
with explicit boundary states and pair choices. -/
theorem decode {k σ : Nat → Int} (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2*(8*k (i+1)-9*k i) = σ i-σ (i+1))
    (pos : 0 < k 0) : ∃ w e : Nat → Nat, (∀ n, Path w e n) ∧
      (∀ i, (w i : Int) = 8*k i-(e i : Int)) ∧
      (∀ i, σ i = 1-2*(e i : Int)) := by
  obtain ⟨w, e, path, vals, signs⟩ := decode_tail unit link pos
  simp only [Nat.zero_add] at vals signs
  refine ⟨w, e, path, ?_, signs⟩
  intro i
  have := vals i
  have := signs i
  omega

/-- A positive rounded coordinate somewhere suffices for existence of a
physical aligned path. -/
theorem of_signed {k σ : Nat → Int} (unit : ∀ i, σ i = 1 ∨ σ i = -1)
    (link : ∀ i, 2*(8*k (i+1)-9*k i) = σ i-σ (i+1))
    (pos : ∃ t, 0 < k t) : ∃ w e : Nat → Nat, ∀ n, Path w e n := by
  obtain ⟨t, ht⟩ := pos
  obtain ⟨w,e,h,_,_⟩ := decode_tail unit link ht
  exact ⟨w,e,h⟩

private theorem zero_defect_transport {k : Nat → Int} {j : Nat}
    (zero : ∀ t, j ≤ t → 8*k (t+1) - 9*k t = 0) (n : Nat) :
    (8^n : Nat)*k (j+n) = (9^n : Nat)*k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : 8*k (j+n+1) = 9*k (j+n) := by have := zero (j+n) (by omega); omega
    change (8^(n+1) : Nat)*k (j+n+1) = (9^(n+1) : Nat)*k j
    rw [Nat.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul,
      Int.mul_assoc, Int.mul_assoc]
    change (8^n : Nat)*(8*k (j+n+1)) = (9^n : Nat)*(9*k j)
    rw [step, Int.mul_left_comm, ih, Int.mul_left_comm]

/-- An integer sequence that is nonzero arbitrarily late must have
nonzero defects arbitrarily late. A defect-free tail would make each
of its coordinates divisible by every power of eight. -/
theorem defects_cofinal {k : Nat → Int} (nz : ∀ T, ∃ j ≥ T, k j ≠ 0) :
    ∀ T, ∃ j ≥ T, 8*k (j+1)-9*k j ≠ 0 := by
  intro T
  apply Classical.byContradiction
  intro h
  obtain ⟨j, hj, nonzero⟩ := nz T
  have zero (t : Nat) (late : j ≤ t) : 8*k (t+1)-9*k t = 0 := by
    apply Classical.byContradiction
    intro ne
    exact h ⟨t, by omega, ne⟩
  let n := (k j).natAbs
  have dvd : ((8^n : Nat) : Int) ∣ (9^n : Nat)*k j :=
    ⟨k (j+n), (zero_defect_transport zero n).symm⟩
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at dvd
  have cop := Nat.Coprime.pow n n (by decide : Nat.Coprime 8 9)
  have divides : 8^n ∣ n := cop.dvd_of_dvd_mul_left dvd
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => nonzero (Int.natAbs_eq_zero.mp z)
  have lower := Nat.le_of_dvd pos divides
  have upper : n < 8^n := Nat.lt_pow_self (by decide)
  omega

end CollatzNearestInteger
