import Std

/-!
# A certificate for reaching zero within the input width

Words are canonical, low bit first. The scanner reads two zeros after the
word, discards its first emission, then trims redundant high zeros. A price
on scanner states certifies local balance. The separate conditions on the
state reached at the end of the scan turn balance into a strict decrement.

Only the table and potential are instance data. No reference countdown
results, finite sample, or search code enters the proof.
-/

namespace OELCountdown

/-- Any relation preserved by a common next digit holds after both folds
read the same word. The two accumulators may have different types. -/
theorem fold_induction {α β : Type} {f : α → Bool → α} {g : β → Bool → β}
    {R : α → β → Prop} {a : α} {b : β} (init : R a b)
    (step : ∀ u v bit, R u v → R (f u bit) (g v bit)) (x : List Bool) :
    R (x.foldl f a) (x.foldl g b) := by
  induction x generalizing a b with
  | nil => exact init
  | cons bit xs ih => exact ih (step a b bit init)

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | i+1, x => iterate f i (f x)

/-- Induction on a countdown, independent of the scanner and of the invariant. -/
theorem countdown {α : Type} {f : α → α} {I : Nat → α → Prop} {goal : α → Prop}
    (step : ∀ i x, I (i+1) x → I i (f x))
    (finish : ∀ x, I 0 x → goal x) {n : Nat} {x : α} (init : I n x) :
    goal (iterate f n x) := by
  induction n generalizing x with
  | zero => exact finish x init
  | succ i ih => exact ih (step i x init)

abbrev Bits := List Bool
def Canonical (x : Bits) : Prop := x = [] ∨ x.getLast? = some true

def trim : Bits → Bits
  | [] => []
  | b :: xs =>
    let ys := trim xs
    if b = false ∧ ys = [] then [] else b :: ys

theorem canonical_trim (x : Bits) : Canonical (trim x) := by
  induction x with
  | nil => exact Or.inl rfl
  | cons b xs ih =>
    unfold Canonical at *
    cases ht : trim xs with
    | nil => cases b <;> simp [trim, ht]
    | cons c ys =>
      rw [ht] at ih
      simpa [trim, ht] using ih

private theorem count_cons (b : Bool) (xs : Bits) :
    (b :: xs).count true = xs.count true + b.toNat := by
  cases b <;> simp

theorem count_trim (x : Bits) : (trim x).count true = x.count true := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp only [trim, count_cons]
    split
    · next h => rw [← ih, h.1, h.2]; rfl
    · rw [count_cons, ih]

variable {n : Nat}
abbrev Table (n : Nat) := Fin n → Bool → Fin n × Bool

def flush (step : Table n) (q : Fin n) : Fin n :=
  (step (step q false).1 false).1

/-- The final state before reading the two flush bits. -/
def lastState (step : Table n) : Fin n → Bits → Fin n
  | q, [] => q
  | q, b :: xs => lastState step (step q b).1 xs

/-- Every emitted bit, including the initial emission and the zero flush. -/
def raw (step : Table n) : Fin n → Bits → Bits
  | q, [] => [(step q false).2, (step (step q false).1 false).2]
  | q, b :: xs => (step q b).2 :: raw step (step q b).1 xs

def tick (step : Table n) (start : Fin n) (x : Bits) : Bits :=
  trim (raw step start x).tail

abbrev run (step : Table n) (start : Fin n) := iterate (tick step start)

/-- Sufficient finite obligations for the normalized additive digit score.
After seeing a one the scanner can never re-enter the start state. Two
trailing zeros take every such state to potential one. Requiring silence
on the third zero from every state also covers all later padding. -/
def Valid (step : Table n) (start : Fin n) (p : Fin n → Nat) : Prop :=
  p start = 0 ∧
  step start false = (start, false) ∧
  (step start true).2 = false ∧
  (∀ q b, (step q b).1 = start → q = start ∧ b = false) ∧
  (∀ q b, p q + b.toNat = p (step q b).1 + (step q b).2.toNat) ∧
  (∀ q, (step (flush step q) false).2 = false) ∧
  (∀ q, q ≠ start → p (flush step q) = 1)

instance (step : Table n) (start : Fin n) (p : Fin n → Nat) :
    Decidable (Valid step start p) := by
  unfold Valid
  infer_instance

variable {step : Table n} {start : Fin n} {p : Fin n → Nat}

/-- Adding padding to the input has no effect on the normalized output.
This justifies stopping the infinite zero extension after two flush bits. -/
theorem tick_pad (h : Valid step start p) (x : Bits) (m : Nat) :
    tick step start (x ++ List.replicate m false) = tick step start x := by
  obtain ⟨_, _, _, _, _, silent, _⟩ := h
  unfold flush at silent
  have extra (q : Fin n) (w : Bits) :
      raw step q (w ++ [false]) = raw step q w ++ [false] := by
    induction w generalizing q with
    | nil => simp [raw, silent q]
    | cons b w ih => simp only [List.cons_append, raw, ih]
  have high (w : Bits) : trim (w ++ [false]) = trim w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.cons_append, trim, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, ← ih, tick, extra]
    have ne : raw step start (x ++ List.replicate m false) ≠ [] := by
      cases x ++ List.replicate m false <;> simp [raw]
    rw [List.tail_append_of_ne_nil ne, high, tick]

theorem balance_scan (h : Valid step start p) (q : Fin n) (x : Bits) :
    (raw step q x).count true + p (flush step (lastState step q x)) =
      x.count true + p q := by
  obtain ⟨_, _, _, _, bal, _, _⟩ := h
  induction x generalizing q with
  | nil =>
    have b₁ := bal q false
    have b₂ := bal (step q false).1 false
    simp only [raw, count_cons, flush, lastState, List.count_nil, Bool.toNat_false] at *
    omega
  | cons b xs ih =>
    have suffix := ih (step q b).1
    have row := bal q b
    rw [raw, lastState, count_cons, count_cons]
    omega

private theorem quiet (h : Valid step start p) (q : Fin n) (x : Bits)
    (he : lastState step q x = start) : q = start ∧ x.count true = 0 := by
  obtain ⟨_, _, _, noReturn, _, _, _⟩ := h
  induction x generalizing q with
  | nil => exact ⟨he, rfl⟩
  | cons b xs ih =>
    have ⟨hq, hs⟩ := ih (step q b).1 he
    have ⟨hstart, hb⟩ := noReturn q b hq
    exact ⟨hstart, by rw [count_cons, hb, hs]; rfl⟩

/-- The emitted one count drops by one, with subtraction truncated at zero. -/
theorem count_tick (h : Valid step start p) (x : Bits) :
    (tick step start x).count true = x.count true - 1 := by
  have bal := balance_scan h start x
  have quietEnd := quiet h start x
  obtain ⟨init, onZero, onOne, _, _, _, liveEnd⟩ := h
  have head : (raw step start x).tail.count true = (raw step start x).count true := by
    cases x with
    | nil => simp [raw, onZero]
    | cons b xs => cases b <;> simp [raw, onZero, onOne]
  rw [tick, count_trim, head]
  rw [init] at bal
  by_cases he : lastState step start x = start
  · have := (quietEnd he).2
    omega
  · have := liveEnd _ he
    omega

def invariant (i : Nat) (x : Bits) : Prop := Canonical x ∧ x.count true ≤ i

theorem initial {x : Bits} (hx : Canonical x) : invariant x.length x :=
  ⟨hx, List.count_le_length⟩

theorem advance (h : Valid step start p) (i : Nat) (x : Bits)
    (hx : invariant (i+1) x) : invariant i (tick step start x) := by
  refine ⟨canonical_trim _, ?_⟩
  have := hx.2
  rw [count_tick h]
  omega

theorem expiry (x : Bits) (hx : invariant 0 x) : x = [] := by
  rcases hx with ⟨hx | hx, hzero⟩
  · exact hx
  · have hin : true ∈ x := List.mem_of_getLast? hx
    have := List.count_pos_iff.mpr hin
    omega

theorem deadline (h : Valid step start p) {x : Bits} (hx : Canonical x) :
    run step start x.length x = [] :=
  countdown (advance h) expiry (initial hx)

/-- The invariant describes the exact remaining time on every canonical input. -/
theorem reaches_iff (h : Valid step start p) {x : Bits} (hx : Canonical x) (t : Nat) :
    run step start t x = [] ↔ x.count true ≤ t := by
  induction t generalizing x with
  | zero =>
    change x = [] ↔ _
    constructor
    · rintro rfl
      exact Nat.le_refl _
    · exact fun he => expiry x ⟨hx, he⟩
  | succ t ih =>
    change run step start t (tick step start x) = [] ↔ _
    rw [ih (x := tick step start x) (canonical_trim _), count_tick h, Nat.sub_le_iff_le_add]

end OELCountdown
