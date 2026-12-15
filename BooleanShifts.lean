import BooleanStreams

/-!
# The two shift machines in InfiniteBooleanMachines.nb

All proofs follow individual wires. In particular, a single true wire
witnesses escape even while each fixed wire settles to false.
-/

namespace BooleanMachine

def shiftLeft : Machine := push false

@[simp] theorem shiftLeft_zeros : shiftLeft zeros = zeros := by
  funext i
  cases i <;> rfl

theorem shiftLeft_finite {x : Bits} (hx : FiniteInput x) :
    FiniteInput (shiftLeft x) := hx.push false

/-- The contents of wire i move to i+t after t ticks. -/
theorem shiftLeft_wire (x : Bits) (t i : Nat) :
    run shiftLeft x t (i+t) = x i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ_end]
    exact ih

/-- All the wires vacated by the shift are false, regardless of the input. -/
theorem shiftLeft_clears (x : Bits) {t i : Nat} (h : i < t) :
    run shiftLeft x t i = false := by
  induction t generalizing i with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ t ih =>
    rw [run_succ_end]
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem shiftLeft_escapes {x : Bits} (hx : Live x) :
    Escapes shiftLeft x := by
  obtain ⟨i, hi⟩ := hx
  intro k
  exact ⟨k, fun s hs =>
    ⟨i+s, Nat.le_trans hs (Nat.le_add_left s i), (shiftLeft_wire x s i).trans hi⟩⟩

theorem shiftLeft_escapes_iff (x : Bits) : Escapes shiftLeft x ↔ Live x := by
  refine ⟨?_, shiftLeft_escapes⟩
  intro escape
  obtain ⟨t, later⟩ := escape 0
  obtain ⟨j, _, lit⟩ := later t (Nat.le_refl t)
  rcases Nat.lt_or_ge j t with h | h
  · rw [shiftLeft_clears x h] at lit
    cases lit
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm t i, shiftLeft_wire] at lit
    exact ⟨i, lit⟩

/-- Read the low wire again at each tick. -/
def parityShift (x : Bits) : Bits := if x 0 then shiftLeft x else tail x

@[simp] theorem parityShift_zeros : parityShift zeros = zeros := rfl

theorem parityShift_finite {x : Bits} (hx : FiniteInput x) :
    FiniteInput (parityShift x) := by
  unfold parityShift
  split
  · exact shiftLeft_finite hx
  · exact hx.tail

theorem parityShift_pair {y : Bits} (h : y 0 = true) :
    parityShift y = shiftLeft y ∧ parityShift (shiftLeft y) = y ∧
    y ≠ shiftLeft y := by
  refine ⟨by simp [parityShift, h], rfl, ?_⟩
  intro eq
  have low : y 0 = false := congrFun eq 0
  rw [h] at low
  cases low

private theorem first_lit_wire {x : Bits} (hx : Live x) :
    ∃ t, x t = true ∧ ∀ i, i < t → x i = false := by
  obtain ⟨j, hj⟩ := hx
  induction j generalizing x with
  | zero => exact ⟨0, hj, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ j ih =>
    cases h : x 0 with
    | true => exact ⟨0, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | false =>
      obtain ⟨t, ht, prev⟩ := ih (x := tail x) hj
      refine ⟨t+1, ht, ?_⟩
      rintro (_|i) hi
      · exact h
      · exact prev i (Nat.lt_of_succ_lt_succ hi)

/-- The initial right shifts consume exactly the consecutive low false wires. -/
theorem parityShift_strip (x : Bits) (t : Nat) (h : ∀ i, i < t → x i = false) :
    ∀ i, run parityShift x t i = x (t+i) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have off : parityShift x = tail x := by simp [parityShift, h 0 (Nat.zero_lt_succ t)]
    intro i
    rw [run_succ, off, ih (tail x) (fun j hj => h (j+1) (Nat.succ_lt_succ hj)), Nat.succ_add]
    rfl

/-- Every nonzero stream enters a genuine two-cycle at the first lit wire.
The proof also works on streams with infinitely many lit wires. -/
theorem parityShift_eventual_pair {x : Bits} (hx : Live x) :
    ∃ t y, (∀ i, i < t → x i = false) ∧ (∀ i, y i = x (t+i)) ∧
      y 0 = true ∧ run parityShift x t = y ∧
      parityShift y = shiftLeft y ∧ parityShift (shiftLeft y) = y ∧
      y ≠ shiftLeft y := by
  obtain ⟨t, ht, prev⟩ := first_lit_wire hx
  have wires := parityShift_strip x t prev
  have lit : run parityShift x t 0 = true := (wires 0).trans ht
  exact ⟨t, _, prev, wires, lit, rfl, parityShift_pair lit⟩

/-- No other cycles occur. A periodic state is zero or a member of the
pair determined by some stream with its low wire lit. -/
theorem parityShift_periodic_iff (x : Bits) :
    (∃ n, run parityShift x (n+1) = x) ↔
      x = zeros ∨ ∃ y, y 0 = true ∧ (x = y ∨ x = shiftLeft y) := by
  constructor
  · rintro ⟨n, ret⟩
    have classify (hx : Live x) : ∃ y, y 0 = true ∧ (x = y ∨ x = shiftLeft y) := by
      obtain ⟨t, y, _, _, lit, entry, on, off, _⟩ := parityShift_eventual_pair hx
      refine ⟨y, lit, ?_⟩
      have late (k : Nat) : ∃ s, run parityShift x (k+s) = x := by
        induction k with
        | zero => exact ⟨0, rfl⟩
        | succ k ih =>
          obtain ⟨s, h⟩ := ih
          refine ⟨s+n, ?_⟩
          rw [Nat.succ_add, ← Nat.add_assoc, Nat.succ_eq_add_one,
            Nat.add_assoc (k+s) n 1, run_add, h, ret]
      have pair (k : Nat) : run parityShift y k = y ∨ run parityShift y k = shiftLeft y := by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [run_succ_end]
          rcases ih with h | h
          · exact Or.inr (by rw [h, on])
          · exact Or.inl (by rw [h, off])
      obtain ⟨s, hs⟩ := late t
      rw [run_add, entry] at hs
      exact hs ▸ pair s
    cases lo : x 0 with
    | true => exact Or.inr (classify ⟨0, lo⟩)
    | false =>
      cases next : x 1 with
      | true => exact Or.inr (classify ⟨1, next⟩)
      | false =>
        left
        funext i
        cases h : x i with
        | false => rfl
        | true =>
          obtain ⟨y, hy, eq⟩ := classify ⟨i, h⟩
          rcases eq with rfl | rfl
          · exact absurd (lo.symm.trans hy) (by decide)
          · exact absurd (next.symm.trans hy) (by decide)
  · rintro (rfl | ⟨y, hy, eq⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨on, off, _⟩ := parityShift_pair hy
      rcases eq with rfl | rfl
      · exact ⟨1, by simp [on, off]⟩
      · exact ⟨1, by simp [on, off]⟩

/-- Explicitly index infinitely many distinct cycles of finite inputs.
Each anchor has wire zero lit and a single further lit wire.
Only the anchor of each pair has its low wire lit. -/
theorem parityShift_infinitely_many_pairs :
    ∃ f : Nat → Bits, Function.Injective f ∧ ∀ i,
      FiniteInput (f i) ∧ f i 0 = true ∧
      parityShift (f i) = shiftLeft (f i) ∧ parityShift (shiftLeft (f i)) = f i ∧
      f i ≠ shiftLeft (f i) := by
  let f : Nat → Bits := fun i => push true (fun j => decide (j = i))
  refine ⟨f, ?_, ?_⟩
  · intro i j eq
    have e := congrFun eq (i+1)
    simpa [f] using e
  · intro i
    have finite : FiniteInput (fun j => decide (j = i)) := by
      exact ⟨i+1, fun j hj => decide_eq_false (Nat.ne_of_gt hj)⟩
    have lit : f i 0 = true := rfl
    exact ⟨finite.push true, lit, parityShift_pair lit⟩

end BooleanMachine
