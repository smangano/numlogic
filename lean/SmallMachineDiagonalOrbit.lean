import SmallMachineDiagonal

/-!
# Recovering the integer orbit from Claude's diagonal levels

This proves the cell correspondence for every bit, including bits beyond the
canonical word where the scanner can still emit ones. A bound on the number
of cells after the leading quiet cells then bounds every integer in the orbit.
-/

namespace SmallMachineDiagonal
open SmallMachineSlow SmallMachineBound

/-- The state on entering bit k of the scan of x. -/
def cursor (c x : Nat) : Nat → State
  | 0 => 0
  | k+1 => SmallMachineSlow.next c (cursor c x k) (low (x / 2^k))

private theorem scan_at {c : Nat} (hf : Flushes c) (x k : Nat) :
    scan c 0 x / 2^k = scan c (cursor c x k) (x / 2^k) := by
  induction k with
  | zero => simp [cursor]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih,
      scan_step hf, cursor]
    have h : out c (cursor c x k) (low (x / 2^k)) < 2 := Nat.mod_lt _ (by decide)
    omega

/-- Output at bit k+1 is bit k of the next integer, since the tick
drops the first emission. -/
private theorem emit_at {c : Nat} (hf : Flushes c) (x k : Nat) :
    emit c (mk (cursor c x (k+1)) (low (x / 2^(k+1)))) =
      low (tick c x / 2^k) := by
  rw [tick, Nat.div_div_eq_div_mul, show 2*2^k = 2^(k+1) from Nat.pow_succ'.symm,
    scan_at hf, scan_step hf]
  apply Fin.ext
  change out c (cursor c x (k+1)) (low (x / 2^(k+1))) = _ % 2
  have h : out c (cursor c x (k+1)) (low (x / 2^(k+1))) < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem sweep_size (c : Nat) (g : Bool) (b : Bit) (ys : List Cell) :
    (sweep c g b ys).length = ys.length + g.toNat := by
  induction ys generalizing b with
  | nil => cases g <;> rfl
  | cons y ys ih =>
    rw [sweep, List.length_cons, List.length_cons, ih]
    omega

theorem level_size (c x s : Nat) : (level c x s).length = s / 2 + 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [level, sweep_size, ih, odd]
    by_cases hs : s % 2 = 1
    · rw [beq_iff_eq.mpr hs, Bool.toNat_true]
      omega
    · rw [beq_eq_false_iff_ne.mpr hs, Bool.toNat_false]
      omega

/-- Input to cell t of a sweep. The initial bit comes from the seed. -/
private def feed (c : Nat) (b : Bit) (ys : List Cell) : Nat → Bit
  | 0 => b
  | t+1 => ys[t]?.elim 0 (emit c)

private theorem sweep_at (c : Nat) (g : Bool) (b : Bit) (ys : List Cell)
    (t : Nat) (ht : t < ys.length + g.toNat) :
    (sweep c g b ys)[t]? = some (mk (ys[t]?.elim 0 (st c)) (feed c b ys t)) := by
  induction ys generalizing b t with
  | nil =>
    cases g with
    | false => simp at ht
    | true =>
      have : t = 0 := by simp at ht; omega
      subst t
      rfl
  | cons y ys ih =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [List.length_cons] at ht
      rw [sweep, List.getElem?_cons_succ, List.getElem?_cons_succ, ih _ _ (by omega)]
      cases t <;> rfl

/-- Cell t of level s is the state and bit at position s − 2t in tick t. -/
theorem level_cell {c : Nat} (hf : Flushes c) (x s t : Nat) (ht : 2*t ≤ s) :
    (level c x s)[t]? = some (mk (cursor c (run c x t) (s - 2*t))
      (low (run c x t / 2^(s - 2*t)))) := by
  induction s generalizing t with
  | zero =>
    have : t = 0 := by omega
    subst t
    simp [level, cursor, run]
  | succ s ih =>
    have hsize : t < (level c x s).length + (odd s).toNat := by
      rw [← sweep_size c (odd s) (low (x / 2^(s+1)))]
      change t < (level c x (s+1)).length
      rw [level_size]
      omega
    rw [level, sweep_at _ _ _ _ _ hsize]
    congr 2
    · by_cases h : 2*t ≤ s
      · rw [ih t h, show s+1 - 2*t = s - 2*t + 1 by omega]
        rfl
      · rw [List.getElem?_eq_none (by rw [level_size]; omega), show s+1 - 2*t = 0 by omega]
        rfl
    · cases t with
      | zero => simp [feed, run]
      | succ t =>
        rw [feed, ih t (by omega), show s - 2*t = (s+1 - 2*(t+1)) + 1 by omega]
        exact emit_at hf _ _

/-- The discarded prefix consists only of quiet cells. -/
theorem before_trim {ys : List Cell} {q y : Cell} {t : Nat}
    (ht : t + (trim q ys).length < ys.length) (hy : ys[t]? = some y) : y = q := by
  induction ys generalizing t with
  | nil => simp at hy
  | cons a ys ih =>
    unfold trim at ht
    rw [List.length_cons] at ht
    by_cases h : a = q
    · rw [List.dropWhile_cons_of_pos (p := (· == q)) (beq_iff_eq.mpr h)] at ht
      cases t with
      | zero => exact (Option.some.inj hy).symm.trans h
      | succ t =>
        rw [List.getElem?_cons_succ] at hy
        exact ih (by unfold trim; omega) hy
    · rw [List.dropWhile_cons_of_neg (by simpa using h), List.length_cons] at ht
      omega

private theorem zero_of_low_bits (x : Nat) (h : ∀ k : Nat, (x / 2^k) % 2 = 0) :
    x = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · exact hz
    have low0 := h 0
    simp at low0
    have high : x / 2 = 0 := by
      apply ih (x / 2) (by omega)
      intro k
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact h (k+1)
    omega

/-- Bit k of tick t occurs at level 2t + k with ⌊k/2⌋ cells to its
right. Thus every bit from position 2B onwards must be trimmed. -/
theorem run_lt_of_levels {c : Nat} (hf : Flushes c) (q : Cell) (hq : q.val % 2 = 0)
    (x B : Nat) (bound : ∀ s, (trim q (level c x s)).length ≤ B) (t : Nat) :
    run c x t < 2^(2*B) := by
  apply Nat.lt_of_div_eq_zero (Nat.two_pow_pos _)
  apply zero_of_low_bits
  intro k
  let s := 2*t + (2*B + k)
  have ht : t + (trim q (level c x s)).length < (level c x s).length := by
    rw [level_size]
    have := bound s
    unfold s at *
    omega
  have hcell := level_cell hf x s t (by unfold s; omega)
  rw [show s - 2*t = 2*B + k by unfold s; omega] at hcell
  have h := congrArg Fin.val (before_trim ht hcell)
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  change 2 * _ + (run c x t / 2^(2*B + k)) % 2 = q.val at h
  omega

theorem cycles_of_levels (c : Nat) (hf : Flushes c) (q : Cell) (hq : q.val % 2 = 0)
    (levels : ∀ x, ∃ B, ∀ s, (trim q (level c x s)).length ≤ B) : Cycles c := by
  refine ⟨hf, fun x => ?_⟩
  obtain ⟨B,hB⟩ := levels x
  exact repeat_of_bounded ⟨2^(2*B), fun t => Nat.le_of_lt (run_lt_of_levels hf q hq x B hB t)⟩

end SmallMachineDiagonal
