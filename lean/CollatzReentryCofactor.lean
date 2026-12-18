import CollatzRunDescent

/-!
# Odd cofactors at successive entries into odd runs

Start at `2^j*q - 1`, take `j` odd shortcuts, and divide the resulting
crest by `2^e`. Write the next state as `2^b*r - 1`. When the cofactors
are odd and the run lengths positive, these are consecutive maximal runs.
The arithmetic results also apply to any supplied run factorization.
-/

namespace CollatzReentryCofactor

open CollatzDescent CollatzRunDescent

/-- The crest factors into the even block and the next odd-run start. -/
def RunLink (j q e b r : Nat) : Prop :=
  3^j * q - 1 = 2^e * (2^b * r - 1)

/-- A link joins states of the same shortcut orbit in exactly the stated
number of steps. This identity allows intermediate visits to either state. -/
theorem orbit_of_link {j q e b r : Nat} (hq : 0 < q)
    (link : RunLink j q e b r) :
    iterate (2^j*q - 1) (j+e) = 2^b*r - 1 :=
  iterate_odd_then_even_of_factor q j e _ hq link

/-- Clearing the powers of two keeps the additive term from the even block. -/
theorem cofactor_identity {j q e b r : Nat} (hq : 0 < q) (hr : 0 < r)
    (link : RunLink j q e b r) :
    2^(b+e)*r + 1 = 3^j*q + 2^e := by
  unfold RunLink at link
  have hcrest : 0 < 3^j*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hnext : 0 < 2^b*r := Nat.mul_pos (Nat.pow_pos (by decide)) hr
  have split : 2^(b+e)*r = 2^e*(2^b*r - 1) + 2^e := calc
    _ = 2^e*(2^b*r) := by rw [Nat.pow_add]; ac_rfl
    _ = 2^e*((2^b*r - 1) + 1) := congrArg (2^e * ·) (by omega)
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- An exact test of cofactor descent, allowing the cutoff to depend on the
current cofactor as well as the three run lengths. -/
theorem cofactor_lt_iff {j q e b r : Nat} (hq : 0 < q) (hr : 0 < r)
    (link : RunLink j q e b r) :
    r < q ↔ 3^j*q + 2^e ≤ 2^(b+e)*q := by
  rw [← cofactor_identity hq hr link]
  constructor
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
  · intro h
    exact Nat.lt_of_mul_lt_mul_left h

/-- A cutoff involving only the run lengths forces a strict decrease. -/
theorem cofactor_lt_of_scale {j q e b r : Nat} (hq : 0 < q) (hr : 0 < r)
    (link : RunLink j q e b r) (scale : 3^j + 2^e ≤ 2^(b+e)) : r < q := by
  apply (cofactor_lt_iff hq hr link).mpr
  calc
    3^j*q + 2^e ≤ 3^j*q + 2^e*q := by
      have h := Nat.mul_le_mul_left (2^e) hq
      simpa using h
    _ = (3^j + 2^e)*q := (Nat.add_mul _ _ _).symm
    _ ≤ 2^(b+e)*q := Nat.mul_le_mul_right q scale

/-- In particular the cofactor decreases whenever the next odd block
has `2^b ≥ 3^j`, however long the positive intervening even block is. -/
theorem cofactor_lt_of_deep_rerun {j q e b r : Nat} (hq : 0 < q) (hr : 0 < r)
    (hj : 0 < j) (he : 0 < e) (link : RunLink j q e b r)
    (deep : 3^j ≤ 2^b) : r < q := by
  apply cofactor_lt_of_scale hq hr link
  have two : 2 ≤ 2^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  have three : 2 ≤ 3^j := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    simp at h
    omega
  have mul : 2^e + 3^j ≤ 2^e * 3^j := by
    have split : 2^e * 3^j = 2^e + (2^e)*(3^j-1) := by
      conv => lhs; rw [show 3^j = 1+(3^j-1) by omega, Nat.mul_add, Nat.mul_one]
    have extra := Nat.mul_le_mul_right (3^j-1) two
    omega
  rw [Nat.pow_add]
  exact Nat.le_trans (by omega : 3^j + 2^e ≤ 2^e*3^j)
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2^e) deep)

/-- A chain meeting the scale cutoff at every link uses up at least one
unit of its initial cofactor per link. -/
theorem cofactor_budget (j q e : Nat → Nat) (N : Nat) (positive : ∀ i, 0 < q i)
    (link : ∀ i < N, RunLink (j i) (q i) (e i) (j (i+1)) (q (i+1)))
    (scale : ∀ i < N, 3^(j i) + 2^(e i) ≤ 2^(j (i+1) + e i)) :
    q N + N ≤ q 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have earlier := ih (fun i hi => link i (by omega)) (fun i hi => scale i (by omega))
    have last := cofactor_lt_of_scale (positive n) (positive (n+1))
      (link n (by omega)) (scale n (by omega))
    omega

/-- Along any infinite concatenation of these actual run links, the scale
cutoff must fail within the first `q 0` links. Apply to a suffix to obtain
arbitrarily late failures. -/
theorem escape_scale (j q e : Nat → Nat) (positive : ∀ i, 0 < q i)
    (link : ∀ i, RunLink (j i) (q i) (e i) (j (i+1)) (q (i+1))) :
    ∃ i < q 0, 2^(j (i+1) + e i) < 3^(j i) + 2^(e i) := by
  apply Classical.byContradiction
  intro h
  have scale i (hi : i < q 0) : 3^(j i) + 2^(e i) ≤ 2^(j (i+1) + e i) := by
    apply Nat.le_of_not_gt
    intro hlt
    exact h ⟨i, hi, hlt⟩
  have bound := cofactor_budget j q e (q 0) positive (fun i _ => link i) scale
  have pos := positive (q 0)
  omega

/-- Starting at any link index, a failure occurs before a further
`q start` links can satisfy the cutoff. -/
theorem arbitrarily_late_scale_failures (j q e : Nat → Nat) (positive : ∀ i, 0 < q i)
    (link : ∀ i, RunLink (j i) (q i) (e i) (j (i+1)) (q (i+1))) (start : Nat) :
    ∃ p, start ≤ p ∧ p < start + q start ∧
      2^(j (p+1) + e p) < 3^(j p) + 2^(e p) := by
  have shifted (i : Nat) := link (start+i)
  obtain ⟨i, hi, failure⟩ := escape_scale (fun i => j (start+i))
    (fun i => q (start+i)) (fun i => e (start+i)) (fun i => positive (start+i))
    (fun i => by simpa [Nat.add_assoc] using shifted i)
  refine ⟨start+i, by omega, ?_, ?_⟩
  · simp only [Nat.add_zero] at hi
    omega
  · simpa [Nat.add_assoc] using failure

end CollatzReentryCofactor
