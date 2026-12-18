import BooleanCollatz

/-!
# The parity trace of the Boolean circuit

A trace records wire zero at every tick. A first discrepancy at input
wire j appears at exactly tick j. This gives a one-wire-at-a-time inverse,
including a unique finite word of the prescribed width for every finite
trace. The infinite inverse need not have a false tail.
-/

namespace BooleanMachine

def parity (x : Bits) : Bits := fun t => run collatz x t 0

def SameLow (n : Nat) (x y : Bits) : Prop := ∀ i, i < n → x i = y i

def FirstDiff (j : Nat) (x y : Bits) : Prop := SameLow j x y ∧ x j ≠ y j

@[simp] theorem parity_zero (x : Bits) : parity x 0 = x 0 := rfl

@[simp] theorem tail_parity (x : Bits) : tail (parity x) = parity (collatz x) := rfl

theorem parity_run (x : Bits) (t i : Nat) :
    parity (run collatz x t) i = parity x (t+i) := by
  simp only [parity, run_add]

theorem sameLow_succ (n : Nat) (x y : Bits) :
    SameLow (n+1) x y ↔ x 0 = y 0 ∧ SameLow n (tail x) (tail y) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h, ht⟩ (_|i) hi
    · exact h
    · exact ht i (Nat.lt_of_succ_lt_succ hi)

theorem sameLow_extend (n : Nat) (x y : Bits) :
    SameLow (n+1) x y ↔ SameLow n x y ∧ x n = y n := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self _)⟩
  · rintro ⟨h, e⟩ i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact e
    · exact h i lt

/-- At a common carry, the output bit either copies or flips both inputs. -/
theorem sameLow_mul_iff (n : Nat) (c : Carry) (x y : Bits) :
    SameLow n (mul c x) (mul c y) ↔ SameLow n x y := by
  induction n generalizing c x y with
  | zero => simp [SameLow]
  | succ n ih =>
    rw [sameLow_succ, sameLow_succ n x y, mul_zero, mul_zero, tail_mul, tail_mul]
    have em : emit c (x 0) = emit c (y 0) ↔ x 0 = y 0 := by
      cases c <;> simp [emit]
    rw [em]
    by_cases h : x 0 = y 0
    · simp only [h, ih]
    · simp only [h, false_and]

/-- The first n parity decisions preserve and recover exactly n input wires. -/
theorem sameLow_parity_iff (n : Nat) (x y : Bits) :
    SameLow n (parity x) (parity y) ↔ SameLow n x y := by
  induction n generalizing x y with
  | zero => simp [SameLow]
  | succ n ih =>
    rw [sameLow_succ, sameLow_succ n x y, parity_zero, parity_zero, tail_parity,
      tail_parity, ih]
    by_cases h : x 0 = y 0
    · cases hy : y 0 <;> simp [collatz, h, hy, sameLow_mul_iff]
    · simp only [h, false_and]

theorem firstDiff_parity_iff (j : Nat) (x y : Bits) :
    FirstDiff j (parity x) (parity y) ↔ FirstDiff j x y := by
  have desc (a b : Bits) : FirstDiff j a b ↔ SameLow j a b ∧ ¬ SameLow (j+1) a b := by
    rw [sameLow_extend]
    exact ⟨fun h => ⟨h.1, fun g => h.2 g.2⟩, fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩⟩
  rw [desc, desc, sameLow_parity_iff, sameLow_parity_iff]

theorem parity_injective : Function.Injective parity := by
  intro x y h
  funext i
  exact (sameLow_parity_iff (i+1) x y).mp (by rw [h]; intro _ _; rfl) i (Nat.lt_succ_self _)

/-- Supply one input wire at a time. If the next tick is incorrect,
flipping this wire corrects it without changing the preceding ticks. -/
def recover (p : Bits) : Nat → Bits
  | 0 => zeros
  | n+1 =>
    let x := recover p n
    if parity x n = p n then x else fun i => if i = n then !x i else x i

theorem recover_spec (p : Bits) (n : Nat) :
    SameLow n (parity (recover p n)) p ∧ ∀ i, n ≤ i → recover p n i = false := by
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨old, off⟩ := ih
    rw [recover]
    split
    next ok =>
      exact ⟨(sameLow_extend _ _ _).mpr ⟨old, ok⟩, fun i hi => off i (by omega)⟩
    next bad =>
      let y : Bits := fun i => if i = n then !(recover p n i) else recover p n i
      have flipped : FirstDiff n (parity y) (parity (recover p n)) := by
        apply (firstDiff_parity_iff _ _ _).mpr
        exact ⟨fun i hi => by simp [y, Nat.ne_of_lt hi], by simp [y]⟩
      refine ⟨(sameLow_extend _ (parity y) p).mpr ⟨?_, ?_⟩, ?_⟩
      · exact fun i hi => (flipped.1 i hi).trans (old i hi)
      · have neq := flipped.2
        cases h : parity (recover p n) n <;> simp [h] at bad neq <;> simp [bad, neq]
      · intro i hi
        simp [Nat.ne_of_gt hi, off i (by omega)]

theorem recover_unique (p x : Bits) (n : Nat) (agree : SameLow n (parity x) p)
    (off : ∀ i, n ≤ i → x i = false) : x = recover p n := by
  obtain ⟨ok, zero⟩ := recover_spec p n
  funext i
  rcases Nat.lt_or_ge i n with hi | hi
  · exact (sameLow_parity_iff n x (recover p n)).mp
      (fun j hj => (agree j hj).trans (ok j hj).symm) i hi
  · rw [off i hi, zero i hi]

/-- The infinite inverse takes each wire as soon as it is determined. -/
def unParity (p : Bits) : Bits := fun i => recover p (i+1) i

theorem parity_unParity (p : Bits) : parity (unParity p) = p := by
  funext i
  have stable : SameLow (i+1) (unParity p) (recover p (i+1)) := by
    intro j hj
    exact (sameLow_parity_iff (j+1) (recover p (j+1)) (recover p (i+1))).mp
      (fun k hk => ((recover_spec p (j+1)).1 k hk).trans
        ((recover_spec p (i+1)).1 k (by omega)).symm) j (Nat.lt_succ_self _)
  exact ((sameLow_parity_iff _ _ _).mpr stable i (Nat.lt_succ_self _)).trans
    ((recover_spec p (i+1)).1 i (Nat.lt_succ_self _))

theorem unParity_parity (x : Bits) : unParity (parity x) = x :=
  parity_injective (parity_unParity _)

theorem parity_bijective : Function.Injective parity ∧ ∀ p, ∃ x, parity x = p :=
  ⟨parity_injective, fun p => ⟨unParity p, parity_unParity p⟩⟩

def AlternatesFrom (x : Bits) (t : Nat) : Prop :=
  ∀ i, t ≤ i → parity x (i+1) = !(parity x i)

private theorem alternates_cycle (z : Bits) (hz : z = one ∨ z = two) :
    AlternatesFrom z 0 := by
  intro i
  induction i generalizing z with
  | zero =>
    rcases hz with rfl | rfl <;> simp [parity, one, two, collatz]
  | succ i ih =>
    intro _
    refine ih (collatz z) ?_ (Nat.zero_le _)
    rcases hz with rfl | rfl <;> simp

/-- An alternating trace beginning now fixes the whole current state,
even with no finiteness condition on the input. -/
theorem alternatesFrom_iff (x : Bits) (t : Nat) :
    AlternatesFrom x t ↔ run collatz x t = one ∨ run collatz x t = two := by
  constructor
  · intro alt
    let z := if parity x t then one else two
    have cycle : z = one ∨ z = two := by unfold z; split <;> simp
    suffices run collatz x t = z by rw [this]; exact cycle
    apply parity_injective
    funext i
    rw [parity_run]
    induction i with
    | zero => cases e : parity x t <;> simp [z, e, one, two]
    | succ i ih =>
      rw [Nat.add_succ, alt (t+i) (by omega), ih, alternates_cycle z cycle i (Nat.zero_le _)]
  · intro cycle i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    simpa only [parity_run, Nat.add_succ] using
      alternates_cycle _ cycle j (Nat.zero_le _)

theorem hitsOne_iff_eventually_alternates (x : Bits) :
    HitsOne x ↔ ∃ t, AlternatesFrom x t := by
  constructor
  · rintro ⟨t, e⟩
    exact ⟨t, (alternatesFrom_iff x t).mpr (.inl e)⟩
  · rintro ⟨t, alt⟩
    rcases (alternatesFrom_iff x t).mp alt with e | e
    · exact ⟨t, e⟩
    · exact ⟨t+1, by rw [run_succ_end, e, collatz_two]⟩

@[simp] theorem parity_ones : parity ones = ones := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    change parity (collatz ones) i = true
    rw [collatz_ones]
    exact ih

theorem ones_not_hitsOne : ¬ HitsOne ones := by
  intro h
  obtain ⟨t, alt⟩ := (hitsOne_iff_eventually_alternates ones).mp h
  have bad := alt t (Nat.le_refl _)
  simp [ones] at bad

/-- The finite scan yields a witnessed mismatch as soon as some
input wire differs. -/
theorem diff_tick_of_diff_wire (x y : Bits) (i : Nat) (diff : x i ≠ y i) :
    ∃ t, t ≤ i ∧ parity x t ≠ parity y t := by
  have scan (j : Nat) :
      SameLow j (parity x) (parity y) ∨ ∃ t, t < j ∧ parity x t ≠ parity y t := by
    induction j with
    | zero => exact .inl (fun t ht => absurd ht (Nat.not_lt_zero _))
    | succ j ih =>
      rcases ih with eq | ⟨t, ht, e⟩
      · by_cases e : parity x j = parity y j
        · exact .inl ((sameLow_extend _ _ _).mpr ⟨eq, e⟩)
        · exact .inr ⟨j, Nat.lt_succ_self _, e⟩
      · exact .inr ⟨t, Nat.lt_succ_of_lt ht, e⟩
  rcases scan (i+1) with same | ⟨t, ht, e⟩
  · exact absurd ((sameLow_parity_iff _ _ _).mp same i (Nat.lt_succ_self _)) diff
  · exact ⟨t, Nat.le_of_lt_succ ht, e⟩

@[simp] theorem parity_zeros : parity zeros = zeros := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- Every finite input emits false arbitrarily late. -/
theorem FiniteInput.false_ticks {x : Bits} (hx : FiniteInput x) (t : Nat) :
    ∃ s, t ≤ s ∧ parity x s = false := by
  obtain ⟨i, hi⟩ := hx.orbit t
  have off := hi i (Nat.le_refl i)
  obtain ⟨j, _, ne⟩ := diff_tick_of_diff_wire (run BooleanMachine.collatz x t) ones i
    (by rw [off]; exact Bool.false_ne_true)
  rw [parity_run, parity_ones] at ne
  exact ⟨t+j, Nat.le_add_right _ _, Bool.eq_false_iff.mpr ne⟩

/-- On live finite inputs true also occurs arbitrarily late. -/
theorem Live.true_ticks {x : Bits} (hx : Live x) (hf : FiniteInput x) (t : Nat) :
    ∃ s, t ≤ s ∧ parity x s = true := by
  obtain ⟨i, hi⟩ := hx.orbit hf t
  obtain ⟨j, _, ne⟩ := diff_tick_of_diff_wire (run BooleanMachine.collatz x t) zeros i
    (by rw [hi]; exact Ne.symm Bool.false_ne_true)
  rw [parity_run, parity_zeros] at ne
  exact ⟨t+j, Nat.le_add_right _ _, by simpa [zeros] using ne⟩

/-- All n low wires lit and all higher wires dark produce exactly n
initial true observations. Thus no fixed trace length distinguishes
the infinite fixed point from all finite inputs. -/
theorem ones_shadow (n : Nat) :
    ∃ x, FiniteInput x ∧ FirstDiff n x ones ∧ FirstDiff n (parity x) ones := by
  let x : Bits := fun i => decide (i < n)
  have finite : FiniteInput x := ⟨n, fun i hi => decide_eq_false (Nat.not_lt_of_le hi)⟩
  have diff : FirstDiff n x ones :=
    ⟨fun i hi => decide_eq_true hi, by simp [x, ones]⟩
  exact ⟨x, finite, diff, by simpa only [parity_ones] using (firstDiff_parity_iff _ _ _).mpr diff⟩

/-- On streams the observable sends each circuit tick to a shift. -/
theorem periodic_iff_trace (x : Bits) (p : Nat) :
    run collatz x p = x ↔ ∀ i, parity x (p+i) = parity x i := by
  constructor
  · intro h i
    rw [← parity_run, h]
  · intro h
    exact parity_injective (funext fun i => (parity_run x p i).trans (h i))

/-- A repeated pair of decisions determines the entire periodic state.
The proof works for the infinite all-true and all-false inputs as well. -/
theorem two_ticks_iff (x : Bits) :
    run collatz x 2 = x ↔ x = zeros ∨ x = ones ∨ x = one ∨ x = two := by
  have unique (y : Bits) (cy : run collatz y 2 = y)
      (h0 : x 0 = y 0) (h1 : x 1 = y 1) (cx : run collatz x 2 = x) : x = y := by
    apply parity_injective
    funext i
    have agree (j : Nat) : parity x j = parity y j ∧ parity x (j+1) = parity y (j+1) := by
      induction j with
      | zero =>
        refine ⟨h0,?_⟩
        change collatz x 0 = collatz y 0
        rw [collatz_low,collatz_low,h1]
      | succ j ih =>
        refine ⟨ih.2,?_⟩
        rw [show j+1+1 = 2+j by omega, (periodic_iff_trace x 2).mp cx,
          (periodic_iff_trace y 2).mp cy]
        exact ih.1
    exact (agree i).1
  constructor
  · intro cx
    cases lo : x 0 <;> cases hi : x 1
    · exact .inl (unique zeros rfl lo hi cx)
    · exact .inr (.inr (.inr (unique two (by simp) lo hi cx)))
    · exact .inr (.inr (.inl (unique one (by simp) lo hi cx)))
    · exact .inr (.inl (unique ones (by simp) lo hi cx))
  · rintro (rfl|rfl|rfl|rfl) <;> simp

theorem finite_two_ticks {x : Bits} (hf : FiniteInput x) (hx : Live x) :
    run collatz x 2 = x ↔ x = one ∨ x = two := by
  have nz : x ≠ zeros := fun h => not_live_zeros (h ▸ hx)
  have no : x ≠ ones := by
    rintro rfl
    obtain ⟨k,h⟩ := hf
    exact Ne.symm Bool.false_ne_true (h k (Nat.le_refl k))
  rw [two_ticks_iff]
  simp [nz,no]

/-- Failure to return and escape through higher wires coincide on finite words. -/
theorem collatz_escape_iff {x : Bits} (hf : FiniteInput x) :
    Escapes collatz x ↔ Fresh collatz x := escapes_iff_fresh hf.orbit

end BooleanMachine
