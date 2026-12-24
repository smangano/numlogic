import CountdownFive
import CountdownCounter

/-!
# Finite control versus one counter for the five-state scanner

This concerns inductive proofs with a moving countdown marker. The reader
can accept any additional configurations consistent with the obligations.
There is no requirement to recognize the reachable set or the exact deadline.
-/

namespace CountdownFive

abbrev Word := List (Option Bool)

/-- Little-endian digits, padded to at least i digits if necessary.
The single marker (none) follows exactly i digits. -/
def mark (i : Nat) (y : Bits) : Word :=
  (y.take i ++ zeros (i - y.length)).map some ++ none :: (y.drop i).map some

theorem mark_split (lo hi : Bits) :
    mark lo.length (lo ++ hi) = lo.map some ++ none :: hi.map some := by
  rw [mark, List.take_left, List.drop_left, List.length_append,
    Nat.sub_eq_zero_of_le (by omega)]
  simp [zeros]

/-- Obligations only on actual well-formed configurations. A cycle can have
any positive period, and the slack c can be chosen before the reader. -/
structure Valid (c : Nat) (accept : Word → Prop) : Prop where
  start (x : Bits) : Canonical x → accept (mark x.length x)
  step (i : Nat) (y : Bits) : Canonical y →
    accept (mark (i+1) y) → accept (mark i (tick y))
  finish (y : Bits) : Canonical y → accept (mark 0 y) → Cyclic (run c y)

/-! ## Upper bound -/

theorem counter_spec (i : Nat) {y : Bits} (hy : Canonical y) :
    CountdownCounter.accepts (mark i y) ↔ y.count true ≤ i := by
  have high : Canonical (y.drop i) := by
    by_cases e : y.length ≤ i
    · exact .inl (List.drop_eq_nil_of_le e)
    right
    rw [List.getLast?_drop, if_neg e]
    exact hy.resolve_left (fun h => e (by simp [h]))
  have cnt := congrArg (List.count true) (List.take_append_drop i y)
  rw [List.count_append] at cnt
  unfold Canonical at high
  rw [mark, CountdownCounter.accepts_marked, and_iff_right high]
  simp [zeros, List.count_append, List.count_replicate]
  omega

/-- The same one-counter reader works for all c, even c = 0. -/
theorem counter_valid (c : Nat) : Valid c CountdownCounter.accepts where
  start x hx := (counter_spec _ hx).mpr List.count_le_length
  step i y hy h := by
    have := (counter_spec _ hy).mp h
    rw [counter_spec _ (canonical_tick _), count_tick]
    omega
  finish y hy h := by
    rw [cyclic_iff (canonical_run hy c), reaches_zero_iff hy]
    exact Nat.le_trans ((counter_spec _ hy).mp h) (Nat.zero_le _)

/-! ## What every inductive reader is forced to do -/

variable {c : Nat} {accept : Word → Prop}

theorem Valid.advance (v : Valid c accept) (n i : Nat) {y : Bits} (hy : Canonical y)
    (h : accept (mark (i+n) y)) : accept (mark i (run n y)) := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih => exact ih (canonical_tick y) (v.step (i+n) y hy h)

/-- A necessary condition for acceptance, independent of how a reader works. -/
theorem Valid.bound (v : Valid c accept) (i : Nat) {y : Bits} (hy : Canonical y)
    (h : accept (mark i y)) : y.count true ≤ i + c := by
  have terminal := v.finish _ (canonical_run hy i)
    (v.advance i 0 hy (by simpa using h))
  rw [cyclic_iff (canonical_run (canonical_run hy i) c),
    reaches_zero_iff (canonical_run hy i), count_run] at terminal
  omega

def low (i : Nat) : Word := (zeros i).map some
def ending (j : Nat) : Word := none :: (pairs false j).map some

private theorem diagonal (i j : Nat) :
    mark i (zeros i ++ pairs false j) = low i ++ ending j := by
  simpa [zeros, low, ending] using mark_split (zeros i) (pairs false j)

/-- Starting from 2j ones forces acceptance of 0^j # (01)^j. -/
theorem Valid.forced (v : Valid c accept) (j : Nat) :
    accept (low j ++ ending j) := by
  have can : Canonical (pairs true (0+j)) := by
    cases j with
    | zero => exact .inl rfl
    | succ j => exact .inr (by rw [Nat.zero_add, pairs_last])
  have start := v.start _ can
  rw [pairs_length, show 2*(0+j) = j+j by omega] at start
  have h := v.advance j j can start
  rw [path_run, path, show pairs true 0 = [] from rfl, List.nil_append, diagonal] at h
  exact h

/-- Shortening the prefix by more than the slack forces rejection, even
though the entire suffix from the marker onwards stays identical. -/
theorem Valid.excluded (v : Valid c accept) {i j : Nat} (gap : i+c < j) :
    ¬ accept (low i ++ ending j) := by
  rw [← diagonal]
  intro h
  have can : Canonical (zeros i ++ pairs false j) := by
    cases j with
    | zero => omega
    | succ j => exact canonical_end _ _ _
  have needed := v.bound i can h
  simp [zeros, List.count_append, List.count_replicate, count_pairs] at needed
  omega

/-! ## Lower bound -/

/-- No finiteness restriction yet. The final predicate is arbitrary. -/
structure Reader (S : Type) where
  initial : S
  transition : S → Option Bool → S
  final : S → Prop

variable {S : Type}

def Reader.state (d : Reader S) (w : Word) : S := w.foldl d.transition d.initial

def Reader.accepts (d : Reader S) (w : Word) : Prop := d.final (d.state w)

/-- A deterministic reader whose states can all be listed. -/
def Regular (L : Word → Prop) : Prop :=
  ∃ (S : Type) (d : Reader S) (states : List S), (∀ s, s ∈ states) ∧ L = d.accepts

theorem Reader.distinguish (d : Reader S) (v : Valid c d.accepts)
    {i j : Nat} (gap : i+c < j) : d.state (low i) ≠ d.state (low j) := by
  intro e
  apply v.excluded gap
  have h := v.forced j
  unfold Reader.accepts Reader.state at h ⊢
  unfold Reader.state at e
  rw [List.foldl_append, e, ← List.foldl_append]
  exact h

/-- Even seeing only zeros, the reader must reach infinitely many states. -/
theorem Reader.unbounded (d : Reader S) (v : Valid c d.accepts) :
    Function.Injective (fun n : Nat => d.state (low ((c+1)*n))) := by
  have diff (a b : Nat) (lt : a < b) :
      d.state (low ((c+1)*a)) ≠ d.state (low ((c+1)*b)) := by
    have le := Nat.mul_le_mul_left (c+1) (show a+1 ≤ b from lt)
    rw [Nat.mul_succ] at le
    exact d.distinguish v (by omega)
  intro a b e
  by_cases h : a = b
  · exact h
  rcases Nat.lt_or_gt_of_ne h with lt | gt
  · exact absurd e (diff a b lt)
  · exact absurd e.symm (diff b a gt)

-- An injective sequence eventually avoids every fixed finite list.
private theorem escapes (f : Nat → S) (hf : Function.Injective f) (ss : List S) :
    ∃ n, ∀ k ≥ n, f k ∉ ss := by
  induction ss with
  | nil => exact ⟨0, by simp⟩
  | cons s ss ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases seen : ∃ i, f i = s
    · obtain ⟨i, rfl⟩ := seen
      refine ⟨max n (i+1), fun k hk mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | tail
      · have := hf eq
        omega
      · exact hn k (by omega) tail
    · refine ⟨n, fun k hk mem => ?_⟩
      exact (List.mem_cons.mp mem).elim (fun eq => seen ⟨k, eq⟩) (hn k hk)

theorem no_regular (v : Valid c accept) : ¬ Regular accept := by
  rintro ⟨S, d, states, covers, rfl⟩
  obtain ⟨n, hn⟩ := escapes _ (d.unbounded v) states
  exact hn n (Nat.le_refl _) (covers _)

/-- At every fixed slack, one counter proves the deadline while every
finite-state inductive reader fails in precisely the same representation. -/
theorem separation (c : Nat) :
    Valid c CountdownCounter.accepts ∧ ∀ L, Valid c L → ¬ Regular L :=
  ⟨counter_valid c, fun _ v => no_regular v⟩

/-! ## The worked example, in ordinary integer notation -/

private def value (x : Bits) : Nat :=
  x.foldr (fun bit high => bit.toNat + 2 * high) 0

example : (List.range 4).map (fun t => value (run t (pairs true 3))) =
    [63, 94, 172, 336] := by decide

example : (List.range 4).map (fun t => value (run t (zeros 2 ++ pairs false 3))) =
    [168, 80, 32, 0] := by decide

-- Same suffix #010101. With no slack, every valid reader must split the pair.
example (v : Valid 0 accept) :
    accept (mark 3 (run 3 (pairs true 3))) ∧ ¬ accept (mark 2 (zeros 2 ++ pairs false 3)) :=
  ⟨v.forced 3, v.excluded (i := 2) (j := 3) (by decide)⟩

end CountdownFive
