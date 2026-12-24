import SmallMachineDiagonal

/-!
# Bounding every level from a price on one parity

After the seed ends, the quiet prefix cannot shorten. The entire list
grows by at most one cell, so the trimmed length increases by at most
one in a single step. This transfers a bound to the other parity even
when many more cells become quiet at once.
-/
namespace SmallMachineDiagonal
open SmallMachineSlow

private theorem length_sweep_le (c : Nat) (grow : Bool) (b : Bit) (ys : List Cell) :
    (sweep c grow b ys).length ≤ ys.length + 1 := by
  induction ys generalizing b with
  | nil => cases grow <;> simp [sweep]
  | cons y ys ih =>
    rw [sweep, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (ih _)

/-- When the incoming bit is zero, any leading quiet cells stay quiet. -/
theorem trim_sweep_le (c : Nat) (q : Cell) (hq : mk (st c q) 0 = q) (he : emit c q = 0)
    (grow : Bool) (ys : List Cell) :
    (trim q (sweep c grow 0 ys)).length ≤ (trim q ys).length + 1 := by
  have aux (zs : List Cell) : (trim q (sweep c grow 0 zs)).length ≤ zs.length + 1 :=
    Nat.le_trans (List.dropWhile_sublist (· == q)).length_le (length_sweep_le c grow 0 zs)
  induction ys with
  | nil => exact aux []
  | cons y ys ih =>
    by_cases hy : y = q
    · subst y
      simpa [sweep, trim, List.dropWhile_cons, hq, he] using ih
    · have e : trim q (y :: ys) = y :: ys := by simp [trim, hy]
      rw [e]
      exact aux _

private theorem odd_succ (k : Nat) : odd (k+1) = !odd k := by
  apply Bool.eq_iff_iff.mpr
  simp [odd]
  omega

/-- After the seed bits end, both sweeps are driven by zeros. -/
theorem level_double (c x s : Nat) (hx : x < 2^(s+1)) :
    level c x (s+2) = double c (odd s) (level c x s) := by
  have hx' : x < 2^(s+2) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  rw [level, level, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', odd_succ]
  rfl

/-- Two double steps to enter the language suffice. Once there, the
initial price plus H bounds the trimmed length on the chosen parity. -/
theorem bounded_levels (c : Nat) (q : Cell) (hq : mk (st c q) 0 = q) (he : emit c q = 0)
    (p : Bool) (Good : List Cell → Prop) (P : List Cell → Int) (H : Int)
    (enter : ∀ ys, Good (double c p (double c p ys)))
    (closed : ∀ ys, Good ys → Good (double c p ys))
    (lower : ∀ ys, Good ys → ((trim q ys).length : Int) ≤ P ys + H)
    (down : ∀ ys, Good ys → P (double c p ys) ≤ P ys) :
    ∀ x, ∃ B, ∀ s, (trim q (level c x s)).length ≤ B := by
  intro x
  obtain ⟨i,hi,hp⟩ : ∃ i, x ≤ i ∧ odd i = p := by
    cases p with
    | false => exact ⟨2*x, by omega, by simp [odd]⟩
    | true => exact ⟨2*x+1, by omega, by simp [odd]⟩
  have zero (s : Nat) (hs : i ≤ s) : x < 2^(s+1) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have step (s : Nat) (hs : i ≤ s) (hpar : odd s = p) :
      level c x (s+2) = double c p (level c x s) := by
    rw [level_double c x s (zero s hs), hpar]
  let n := i + 4
  have base : Good (level c x n) := by
    change Good (level c x (i+2+2))
    rw [step (i+2) (by omega) (by simpa [odd] using hp), step i (by omega) hp]
    exact enter _
  let bound := P (level c x n)
  have keep (k : Nat) :
      Good (level c x (n+2*k)) ∧ P (level c x (n+2*k)) ≤ bound := by
    induction k with
    | zero => exact ⟨base, Int.le_refl _⟩
    | succ k ih =>
      have par : odd (n+2*k) = p := by
        rw [← hp]
        unfold odd
        rw [show (n+2*k)%2 = i%2 by omega]
      rw [show n+2*(k+1) = n+2*k+2 by omega, step _ (by omega) par]
      exact ⟨closed _ ih.1, Int.le_trans (down _ ih.1) ih.2⟩
  obtain ⟨b,hb⟩ := SmallMachineBound.finite_max (fun s => (trim q (level c x s)).length) n
  refine ⟨max b ((bound + H).toNat + 1), ?_⟩
  intro s
  by_cases hs : s < n
  · exact Nat.le_trans (hb _ hs) (Nat.le_max_left _ _)
  let k := (s-n)/2
  have h := keep k
  have len : (trim q (level c x (n+2*k))).length ≤ (bound + H).toNat := by
    have := lower _ h.1
    omega
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  rcases show s = n+2*k ∨ s = n+2*k+1 by omega with e | e
  · rw [e]
    omega
  · rw [e, level, Nat.div_eq_of_lt (zero (n+2*k) (by omega))]
    exact Nat.le_trans (trim_sweep_le c q hq he _ _) (Nat.succ_le_succ len)

end SmallMachineDiagonal
