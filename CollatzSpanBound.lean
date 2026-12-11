import CollatzHankelBox

/-!
# A dimension bound for successive separating linear forms

If each vector can be distinguished from all its predecessors by a
linear form on d coordinates vanishing there, there are at most d
vectors. The proof uses integer elimination with no division.
-/

namespace CollatzSpanBound

private def separated (d : Nat) (v : Nat → Nat → Int) (i : Nat) : Prop :=
  ∃ f : (Nat → Int) → Int,
    (∀ w z : Nat → Int, f (fun j => w j + z j) = f w + f z) ∧
    (∀ a : Int, ∀ w, f (fun j => a * w j) = a * f w) ∧
    (∀ w z, (∀ j < d, w j = z j) → f w = f z) ∧
    (∀ k < i, f (v k) = 0) ∧ f (v i) ≠ 0

private def clearAt (d : Nat) (v : Nat → Int) (j : Nat) :=
  if j = d then 0 else v j

private theorem drop_last (d : Nat) (v : Nat → Nat → Int) (i : Nat)
    (last : ∀ k ≤ i, v k d = 0) (sep : separated (d+1) v i) :
    separated d v i := by
  obtain ⟨f, add, scale, limited, prior, here⟩ := sep
  have same (k : Nat) (hk : k ≤ i) : clearAt d (v k) = v k := by
    funext j
    by_cases e : j = d
    · simp [clearAt, e, last k hk]
    · simp [clearAt, e]
  refine ⟨fun w => f (clearAt d w), ?_, ?_, ?_, ?_, ?_⟩
  · intro w z
    rw [← add]
    apply congrArg f
    funext j
    by_cases e : j = d <;> simp [clearAt, e]
  · intro a w
    rw [← scale]
    apply congrArg f
    funext j
    by_cases e : j = d <;> simp [clearAt, e]
  · intro w z agree
    apply limited
    intro j hj
    by_cases e : j = d
    · simp [clearAt, e]
    · simp [clearAt, e, agree j (by omega)]
  · intro k hk
    change f (clearAt d (v k)) = 0
    rw [same k (by omega)]
    exact prior _ hk
  · change f (clearAt d (v i)) ≠ 0
    rwa [same i (Nat.le_refl _)]

private theorem first_pivot (m d : Nat) (v : Nat → Nat → Int)
    (existsPivot : ∃ i < m, v i d ≠ 0) :
    ∃ i < m, v i d ≠ 0 ∧ ∀ k < i, v k d = 0 := by
  induction m with
  | zero => obtain ⟨i, hi, _⟩ := existsPivot; omega
  | succ m ih =>
    by_cases earlier : ∃ i < m, v i d ≠ 0
    · obtain ⟨i, hi, h⟩ := ih earlier
      exact ⟨i, by omega, h⟩
    · have zero (k : Nat) (hk : k < m) : v k d = 0 := by
        apply Classical.byContradiction
        exact fun ne => earlier ⟨k, hk, ne⟩
      obtain ⟨i, hi, ne⟩ := existsPivot
      have eq : i = m := by
        by_cases lt : i < m
        · exact False.elim (ne (zero i lt))
        omega
      exact ⟨m, by omega, eq ▸ ne, zero⟩

private theorem bound (m d : Nat) (v : Nat → Nat → Int)
    (sep : ∀ i < m, separated d v i) : m ≤ d := by
  induction d generalizing m v with
  | zero =>
    by_cases pos : 0 < m
    · obtain ⟨f, _, scale, limited, _, here⟩ := sep 0 pos
      have eq := limited (v 0) (fun j => 0 * v 0 j) (by intro j hj; omega)
      rw [scale, Int.zero_mul] at eq
      exact False.elim (here eq)
    omega
  | succ d ih =>
    by_cases found : ∃ i < m, v i d ≠ 0
    · obtain ⟨p, hp, pivot, earlier⟩ := first_pivot m d v found
      let idx (i : Nat) := if i < p then i else i+1
      have under (i : Nat) (hi : i < m-1) : idx i < m := by
        unfold idx
        split <;> omega
      have strict (k i : Nat) (hk : k < i) : idx k < idx i := by
        unfold idx
        split <;> split <;> omega
      let u (i j : Nat) := v p d * v (idx i) j + (-v (idx i) d) * v p j
      have zero (i : Nat) : u i d = 0 := by
        unfold u
        rw [Int.neg_mul, Int.mul_comm (v p d)]
        omega
      have projected (i : Nat) (hi : i < m-1) : separated d u i := by
        apply drop_last d u i (fun k _ => zero k)
        obtain ⟨f, add, scale, limited, prior, here⟩ := sep (idx i) (under i hi)
        have eval (k : Nat) (hk : k ≤ i) : f (u k) = v p d * f (v (idx k)) := by
          unfold u
          rw [add, scale, scale]
          by_cases h : p < idx i
          · rw [prior p h, Int.mul_zero, Int.add_zero]
          · have hk' : idx k < p := by unfold idx at *; split at h <;> split <;> omega
            rw [earlier _ hk', Int.neg_zero, Int.zero_mul, Int.add_zero]
        refine ⟨f, add, scale, limited, ?_, ?_⟩
        · intro k hk
          rw [eval k (by omega), prior _ (strict k i hk), Int.mul_zero]
        · rw [eval i (Nat.le_refl _)]
          exact Int.mul_ne_zero pivot here
      have := ih (m-1) u projected
      omega
    · have projected (i : Nat) (hi : i < m) : separated d v i := by
        apply drop_last d v i _ (sep i hi)
        intro k hk
        exact Classical.byContradiction (fun ne => found ⟨k, by omega, ne⟩)
      exact Nat.le_succ_of_le (ih m v projected)

/-- A triangular array of evaluations with nonzero diagonal requires
at least as many input coordinates as there are separating forms. -/
theorem triangular (m d : Nat) (v : Nat → Nat → Int)
    (sep : ∀ i < m, ∃ f : (Nat → Int) → Int,
      (∀ w z : Nat → Int, f (fun j => w j + z j) = f w + f z) ∧
      (∀ a : Int, ∀ w, f (fun j => a * w j) = a * f w) ∧
      (∀ w z, (∀ j < d, w j = z j) → f w = f z) ∧
      (∀ k < i, f (v k) = 0) ∧ f (v i) ≠ 0) : m ≤ d :=
  bound m d v sep

end CollatzSpanBound
