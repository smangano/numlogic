import CollatzDescent

/-! Parity words for the ordinary shortcut Collatz map, in trajectory order.
The affine equation alone forces all the claimed parities. -/

namespace CollatzCycleWords

open CollatzDescent

/-- Number of odd steps specified by a word. -/
def ones : List Bool → Nat
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1

/-- Constant term before division by the full power of two. -/
def offset : List Bool → Nat
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3 ^ ones w + 2 * offset w

/-- The actual shortcut orbit from n has the specified successive parities. -/
def Follows : List Bool → Nat → Prop
  | [], _ => True
  | b :: w, n => n % 2 = b.toNat ∧ Follows w (step n)

theorem ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones, ih, Nat.add_right_comm]

/-- The numerator of a concatenated parity word combines both offsets. -/
theorem offset_append (u v : List Bool) :
    offset (u ++ v) = 3 ^ ones v * offset u + 2 ^ u.length * offset v := by
  induction u with
  | nil => simp [offset]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, offset, List.length_cons, Nat.pow_succ',
      ones_append, Nat.pow_add, ih, Nat.mul_add]
    · ac_rfl
    · ac_rfl

private theorem three_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  rw [Nat.pow_mod]; simp

private theorem halve (m t k a : Nat) (odd : m % 2 = 1) :
    2*a = m*t + 2*k ↔ t%2 = 0 ∧ a = m*(t/2) + k := by
  constructor
  · intro eq
    have e : (m*t+2*k)%2=0 := by rw [← eq]; omega
    have h : t%2=0 := by simpa [Nat.add_mod, Nat.mul_mod m t 2, odd] using e
    have ht : t=2*(t/2) := by omega
    have hmul : m*t=2*(m*(t/2)) := by
      calc m*t = m*(2*(t/2)) := congrArg (m*·) ht
           _ = _ := by ac_rfl
    rw [hmul] at eq
    exact ⟨h, by omega⟩
  · rintro ⟨h, rfl⟩
    have ht : t=2*(t/2) := by omega
    rw [Nat.mul_add, Nat.mul_left_comm 2 m, ← ht]

/-- The affine endpoint equation recognizes the actual itinerary as well as
its endpoint, without a separate parity test. -/
theorem affine_iff (w : List Bool) (n y : Nat) :
    2^w.length*y = 3^(ones w)*n + offset w ↔
      Follows w n ∧ iterate n w.length = y := by
  induction w generalizing n with
  | nil => simp [ones, offset, Follows, eq_comm]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [List.length_cons, Nat.pow_succ' (m := 2), Nat.mul_assoc, ones, offset,
        Follows, Bool.toNat_false, iterate_succ]
      rw [halve _ _ _ _ (three_odd _)]
      constructor
      · rintro ⟨h, e⟩
        have s : step n=n/2 := by simp [step, h]
        exact ⟨⟨h, s ▸ ((ih (n/2)).mp e).1⟩, s ▸ ((ih (n/2)).mp e).2⟩
      · rintro ⟨⟨h, m⟩, e⟩
        have s : step n=n/2 := by simp [step, h]
        exact ⟨h, (ih (n/2)).mpr (s ▸ ⟨m, e⟩)⟩
    | true =>
      simp only [List.length_cons, Nat.pow_succ', ones, offset, Follows, Bool.toNat_true,
        iterate_succ]
      have regroup : (3*3^ones w)*n+(3^ones w+2*offset w) =
          3^ones w*(3*n+1) + 2*offset w := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      rw [Nat.mul_assoc 2, regroup, halve _ _ _ _ (three_odd _)]
      constructor
      · rintro ⟨h, e⟩
        have hn : n%2=1 := by omega
        have s : step n=(3*n+1)/2 := by simp [step, hn]
        exact ⟨⟨hn, s ▸ ((ih ((3*n+1)/2)).mp e).1⟩, s ▸ ((ih ((3*n+1)/2)).mp e).2⟩
      · rintro ⟨⟨hn, m⟩, e⟩
        have s : step n=(3*n+1)/2 := by simp [step, hn]
        exact ⟨by omega, (ih ((3*n+1)/2)).mpr (s ▸ ⟨m, e⟩)⟩

/-- For a positive denominator, the word closes a trajectory precisely when
its numerator is divisible by that denominator. This includes n=0; a
lower cutoff on the quotient below isolates nontrivial positive cycles. -/
theorem cycle_dvd_iff (w : List Bool) (contracts : 3^ones w < 2^w.length) :
    (2^w.length-3^ones w) ∣ offset w ↔
      ∃ n, Follows w n ∧ iterate n w.length = n := by
  have sum := Nat.sub_add_cancel (Nat.le_of_lt contracts)
  constructor
  · rintro ⟨n, e⟩
    refine ⟨n, (affine_iff w n n).mp ?_⟩
    conv => lhs; rw [← sum, Nat.add_mul]
    omega
  · rintro ⟨n, h⟩
    have eq := (affine_iff w n n).mpr h
    conv at eq => lhs; rw [← sum, Nat.add_mul]
    exact ⟨n, by omega⟩

/-- A finite arithmetic test for a nontrivial positive cycle. The quotient
must exceed 2 to exclude the shortcut cycle 1,2. The word need not have
minimal period. -/
theorem nontrivial_iff (w : List Bool) (nonempty : w ≠ []) :
    (∃ n > 2, Follows w n ∧ iterate n w.length = n) ↔
      3^ones w < 2^w.length ∧
      (2^w.length - 3^ones w) ∣ offset w ∧
      2 < offset w / (2^w.length - 3^ones w) := by
  constructor
  · rintro ⟨n, hn, m, loop⟩
    have eq := (affine_iff w n n).mpr ⟨m, loop⟩
    have le : 3^ones w ≤ 2^w.length := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
      omega
    have contracts : 3^ones w < 2^w.length := by
      cases w with
      | nil => contradiction
      | cons b v =>
        have odd := three_odd (ones (b::v))
        simp only [List.length_cons, Nat.pow_succ' (m := 2)] at le ⊢
        omega
    have pos : 0 < 2^w.length - 3^ones w := by omega
    have sum := Nat.sub_add_cancel le
    conv at eq => lhs; rw [← sum, Nat.add_mul]
    have product : offset w = (2^w.length-3^ones w)*n := by omega
    exact ⟨contracts, ⟨n, product⟩, by rw [product, Nat.mul_div_cancel_left _ pos]; exact hn⟩
  · rintro ⟨contracts, div, large⟩
    obtain ⟨n, prod⟩ := div
    have pos : 0 < 2^w.length - 3^ones w := by omega
    rw [prod, Nat.mul_div_cancel_left _ pos] at large
    refine ⟨n, large, (affine_iff w n n).mp ?_⟩
    have sum := Nat.sub_add_cancel (Nat.le_of_lt contracts)
    conv => lhs; rw [← sum, Nat.add_mul]
    omega

end CollatzCycleWords
