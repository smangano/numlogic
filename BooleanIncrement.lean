import BooleanStreams

/-!
# A ripple incrementer on Boolean streams

Wire zero receives a carry. Each wire passes it on exactly when the
wire and the incoming carry are both true. Dropping the low wire turns
two ticks of this machine into one tick of the same machine. We use
this identity to prove escape by induction on the wire to get past.
-/

namespace BooleanMachine

/-- The incoming carry at a wire. -/
def incCarry (x : Bits) : Bits
  | 0 => true
  | i + 1 => incCarry x i && x i

def increment : Machine := fun x i => x i ^^ incCarry x i

/-- The incoming carry in the notebook is the AND of all lower wires. -/
theorem incCarry_iff (x : Bits) (i : Nat) :
    incCarry x i = true ↔ ∀ j, j < i → x j = true := by
  induction i with
  | zero => simp [incCarry]
  | succ i ih =>
    rw [incCarry, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨low, top⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact low j lt
      · exact top
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self i)⟩

@[simp] theorem increment_low (x : Bits) : increment x 0 = !x 0 := by
  simp [increment, incCarry]

theorem incCarry_tail (x : Bits) (i : Nat) :
    incCarry x (i+1) = (x 0 && incCarry (tail x) i) := by
  induction i with
  | zero => simp [incCarry]
  | succ i ih =>
    rw [incCarry, ih, incCarry, Bool.and_assoc]
    rfl

/-- The upper wires change only when the low wire passes a carry. -/
theorem tail_increment (x : Bits) :
    tail (increment x) = if x 0 then increment (tail x) else tail x := by
  funext i
  change (x (i+1) ^^ incCarry x (i+1)) = _
  rw [incCarry_tail]
  cases x 0 <;> simp [increment, tail]

theorem increment_twice (x : Bits) :
    increment (increment x) = push (x 0) (increment (tail x)) := by
  have h : tail (increment (increment x)) = increment (tail x) := by
    rw [tail_increment, increment_low, tail_increment]
    cases x 0 <;> rfl
  rw [← h, ← Bool.not_not (x 0), ← increment_low, ← increment_low, push_tail]

theorem increment_ones : increment ones = zeros := by
  have pass (i : Nat) : incCarry ones i = true := by
    induction i with
    | zero => rfl
    | succ i ih => simp [incCarry, ih, ones]
  funext i
  simp [increment, pass, ones, zeros]

theorem FiniteInput.increment {x : Bits} (hx : FiniteInput x) :
    FiniteInput (BooleanMachine.increment x) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k+1, ?_⟩
  rintro (_ | i) hi
  · omega
  · simp [BooleanMachine.increment, incCarry, hk i (by omega), hk (i+1) (by omega)]

/-- A false wire somewhere guarantees a true output somewhere. -/
theorem increment_live_of_false (x : Bits) (i : Nat) (hi : x i = false) :
    Live (increment x) := by
  induction i generalizing x with
  | zero => exact ⟨0, by simp [hi]⟩
  | succ i ih =>
    cases h : x 0 with
    | false => exact ⟨0, by simp [h]⟩
    | true =>
      obtain ⟨j, hj⟩ := ih (tail x) hi
      refine ⟨j+1, ?_⟩
      change tail (increment x) j = true
      rw [tail_increment, h]
      exact hj

/-- The upper wires see one tick in every two. One unpaired tick can
either advance those wires once or leave them unchanged. -/
theorem increment_tail_clock (x : Bits) (s : Nat) :
    ∃ n, s ≤ n+n+1 ∧ n+n ≤ s+1 ∧
      tail (run increment x s) = run increment (tail x) n := by
  match s with
  | 0 => exact ⟨0, by decide, by decide, rfl⟩
  | 1 =>
    change ∃ n, 1 ≤ n+n+1 ∧ n+n ≤ 1+1 ∧ tail (increment x) = _
    rw [tail_increment]
    cases x 0 with
    | false => exact ⟨0, by decide, by decide, rfl⟩
    | true => exact ⟨1, by decide, by decide, rfl⟩
  | s+2 =>
    obtain ⟨n, hn, hn', eq⟩ := increment_tail_clock (increment (increment x)) s
    rw [show tail (increment (increment x)) = increment (tail x) by
      rw [increment_twice, tail_push]] at eq
    exact ⟨n+1, by omega, by omega, eq⟩

theorem FiniteInput.run_increment {x : Bits} (hx : FiniteInput x) (s : Nat) :
    FiniteInput (run BooleanMachine.increment x s) := by
  induction s generalizing x with
  | zero => exact hx
  | succ s ih => exact ih hx.increment

/-- To prove escape it suffices that some wire is lit at every
sufficiently late tick, for each suffix of the initial stream. -/
private theorem escape_of_liveness (P : Bits → Prop)
    (closed : ∀ x, P x → P (tail x))
    (eventually : ∀ x, P x → ∃ t, ∀ s, t ≤ s → Live (run increment x s))
    (x : Bits) (hx : P x) : Escapes increment x := by
  intro k
  induction k generalizing x with
  | zero =>
    obtain ⟨t, ht⟩ := eventually x hx
    refine ⟨t, fun s hs => ?_⟩
    obtain ⟨i, hi⟩ := ht s hs
    exact ⟨i, Nat.zero_le _, hi⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih (tail x) (closed x hx)
    refine ⟨t+t, ?_⟩
    intro s hs
    obtain ⟨n, hn, _, eq⟩ := increment_tail_clock x s
    obtain ⟨i, hi, lit⟩ := ht n (by omega)
    rw [← eq] at lit
    exact ⟨i+1, Nat.succ_le_succ hi, lit⟩

private theorem live_after_tick (x : Bits) (hx : FiniteInput x) (s : Nat) :
    Live (run increment x (s+1)) := by
  obtain ⟨j, hj⟩ := hx.run_increment s
  rw [run_succ_end]
  exact increment_live_of_false _ j (hj j (Nat.le_refl _))

/-- For an eventually false input, each finite bank of wires is eventually
too small to contain all the true bits. -/
theorem increment_escapes (x : Bits) (hx : FiniteInput x) : Escapes increment x := by
  apply escape_of_liveness FiniteInput (fun _ h => h.tail) _ x hx
  intro y hy
  refine ⟨1, ?_⟩
  rintro (_ | s) hs
  · exact absurd hs (Nat.not_succ_le_zero 0)
  · exact live_after_tick y hy s

/-- Even on arbitrary streams the moving-wire statement holds. Such
streams need not have finite width at any time. They either never hit
the all-false stream or start a finite-input orbit when they do. -/
theorem increment_escapes_all (x : Bits) : Escapes increment x := by
  apply escape_of_liveness (fun _ => True) (fun _ _ => trivial) _ x trivial
  intro y _
  by_cases hits : ∃ n, run increment y n = zeros
  · obtain ⟨n, hn⟩ := hits
    refine ⟨n+1, ?_⟩
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [show n+1+m = n+(m+1) by omega, run_add, hn]
    exact live_after_tick zeros finite_zeros m
  · refine ⟨0, ?_⟩
    intro s _
    apply Classical.byContradiction
    intro dark
    apply hits
    refine ⟨s, ?_⟩
    funext i
    cases h : run increment y s i with
    | false => rfl
    | true => exact False.elim (dark ⟨i, h⟩)

end BooleanMachine
