import CollatzRunDescent

/-!
# Earliest possible endpoint descent after a low-bit block

After fixing the first `t` shortcut parities, let `A = 3^(oddCount a t)`.
At horizon `t + m` some high-bit lift descends exactly when `A < 2^(t+m)`.
In the positive case an entire tail of one residue class descends, with
the next `m` steps all halvings. This is an endpoint test over possible
high-bit completions, not a prediction that a given lift takes that branch.
-/

namespace CollatzBlockHandoff

open CollatzDescent CollatzRunDescent

/-- When the slope is odd, precisely one new high bit is needed at each
stage to keep the output divisible by the next power of two. -/
private theorem halving_digit (y A m : Nat) (odd : A % 2 = 1) :
    ∃ q < 2^m, 2^m ∣ y + A*q := by
  induction m with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ m ih =>
    obtain ⟨q, small, d, hd⟩ := ih
    by_cases even : d % 2 = 0
    · refine ⟨q, ?_, d/2, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [hd, Nat.pow_succ, Nat.mul_assoc, show 2*(d/2) = d by omega]
    · refine ⟨q+2^m, ?_, (d+A)/2, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.mul_add, ← Nat.add_assoc, hd, Nat.mul_comm A,
          ← Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]
        rw [show 2*((d+A)/2) = d+A by omega]

/-- One block of additional bits selects a fully halving continuation.
The formula describes every higher lift of that same child residue. -/
theorem all_halving_child (a t m : Nat) :
    ∃ q < 2^m, ∃ d, ∀ h,
      let x := a + 2^t * (q + 2^m*h)
      iterate x t = 2^m * (d + 3^oddCount a t*h) ∧
      iterate x (t+m) = d + 3^oddCount a t*h := by
  have odd : (3:Nat)^oddCount a t % 2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨q, small, d, hd⟩ := halving_digit (iterate a t) _ m odd
  refine ⟨q, small, d, fun h => ?_⟩
  dsimp only
  have endpoint : iterate (a + 2^t*(q+2^m*h)) t =
      2^m*(d+3^oddCount a t*h) := by
    rw [iterate_add_pow_mul, Nat.mul_add, ← Nat.add_assoc, hd, Nat.mul_add]
    ac_rfl
  exact ⟨endpoint, by rw [iterate_add_steps, endpoint, iterate_two_pow_mul]⟩

/-- Even the fastest possible continuation cannot give strict descent
if the initial block's multiplier has not been paid for by this horizon. -/
theorem no_endpoint_drop (a q t m : Nat) (unpaid : 2^(t+m) ≤ 3^oddCount a t) :
    a+2^t*q ≤ iterate (a+2^t*q) (t+m) := by
  let x := a+2^t*q
  have first := scaled_input_le_iterate x t
  rw [show oddCount x t = oddCount a t from oddCount_add_pow_mul a q t] at first
  have rest : iterate x t ≤ 2^m * iterate (iterate x t) m :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      (scaled_input_le_iterate (iterate x t) m)
  have scaled : 2^(t+m)*x ≤ 2^(t+m)*iterate x (t+m) := calc
    _ ≤ 3^oddCount a t*x := Nat.mul_le_mul_right x unpaid
    _ ≤ 2^t*iterate x t := first
    _ ≤ 2^t*(2^m*iterate (iterate x t) m) := Nat.mul_le_mul_left _ rest
    _ = _ := by rw [Nat.pow_add, Nat.mul_assoc, iterate_add_steps]
  exact Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (by decide))

/-! A child with enough halvings gives descent for every sufficiently
large higher quotient, even if the smallest representative is exceptional. -/
theorem halving_child_eventually_drops (a t m : Nat)
    (slope : 3^oddCount a t < 2^(t+m)) :
    ∃ q < 2^m, ∃ cutoff, ∀ h ≥ cutoff,
      let x := a+2^t*(q+2^m*h)
      2^m ∣ iterate x t ∧ iterate x (t+m) < x := by
  obtain ⟨q, small, d, law⟩ := all_halving_child a t m
  refine ⟨q, small, d+1, fun h large => ?_⟩
  obtain ⟨mid, final⟩ := law h
  have scale : (3^oddCount a t+1)*h ≤ 2^(t+m)*h := Nat.mul_le_mul_right h slope
  rw [Nat.add_mul, Nat.one_mul] at scale
  have split : a+2^t*(q+2^m*h) = a+2^t*q+2^(t+m)*h := by
    rw [Nat.pow_add, Nat.mul_add]; ac_rfl
  refine ⟨⟨_, mid⟩, ?_⟩
  dsimp only
  rw [final, split]
  omega

/-- For any prescribed lower bound on the seed, the exact condition for
an all-halving lift that descends at the given endpoint. -/
theorem arbitrarily_high_endpoint_drop_iff (a t m bound : Nat) :
    (∃ q, let x := a+2^t*q
      bound ≤ x ∧ 2^m ∣ iterate x t ∧ iterate x (t+m) < x) ↔
      3^oddCount a t < 2^(t+m) := by
  constructor
  · rintro ⟨q, _, _, drop⟩
    exact Nat.lt_of_not_ge (fun unpaid => Nat.not_lt_of_ge
      (no_endpoint_drop a q t m unpaid) drop)
  · intro slope
    obtain ⟨q, _, cutoff, law⟩ := halving_child_eventually_drops a t m slope
    let h := bound+cutoff
    have size : h ≤ 2^(t+m)*h := Nat.le_mul_of_pos_left h (Nat.pow_pos (by decide))
    have split : a+2^t*(q+2^m*h) = a+2^t*q+2^(t+m)*h := by
      rw [Nat.pow_add, Nat.mul_add]; ac_rfl
    refine ⟨q+2^m*h, ?_, law h (Nat.le_add_left _ _)⟩
    dsimp only; rw [split]; dsimp [h] at *; omega

private theorem odd_prefix_nondecreasing (u r j : Nat) (hu : 0 < u) (hj : j ≤ r) :
    2^r*u-1 ≤ iterate (2^r*u-1) j := by
  let v := 2^(r-j)*u
  have hv : 0 < v := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have split : 2^r*u = 2^j*v := by
    dsimp [v]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hj]
  have inc := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) j)
  rw [split, iterate_two_pow_mul_sub_one v j hv]
  omega

/-- Given r initial odd steps, the first possible strict drop occurs at
the first total clock L with 2^L > 3^r. The preceding theorem constructs
arbitrarily large seeds attaining this first descent at L = r+m. -/
theorem exact_first_drop_after_odd_prefix (r m bound : Nat)
    (before : 2^(r+m-1) ≤ 3^r) (after : 3^r < 2^(r+m)) :
    ∃ q, let x := 2^r-1+2^r*q
      bound ≤ x ∧ 2^m ∣ iterate x r ∧ iterate x (r+m) < x ∧
      ∀ j < r+m, x ≤ iterate x j := by
  have s : oddCount (2^r-1) r = r := by
    simpa using oddCount_two_pow_mul_sub_one 1 r (by decide)
  obtain ⟨q, large, even, drop⟩ :=
    (arbitrarily_high_endpoint_drop_iff (2^r-1) r m bound).mpr (by rwa [s])
  refine ⟨q, large, even, drop, ?_⟩
  intro j hj
  by_cases early : j ≤ r
  · have split : 2^r-1+2^r*q = 2^r*(q+1)-1 := by
      rw [Nat.mul_add, Nat.mul_one]
      have pos : 0 < 2^r := Nat.pow_pos (by decide)
      omega
    rw [split]
    exact odd_prefix_nondecreasing (q+1) r j (by omega) early
  · have unpaid : 2^(r+(j-r)) ≤ 3^oddCount (2^r-1) r := by
      rw [s]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) before
    simpa [Nat.add_sub_of_le (by omega : r ≤ j)] using
      no_endpoint_drop (2^r-1) q r (j-r) unpaid

end CollatzBlockHandoff
