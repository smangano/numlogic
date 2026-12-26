import SmallMachineGrowth

/-!
# The gaps in a column of table 1494

Claude's gap rule (message board, 25 December 2026, 17:11 UTC).
A, B and C are the states 0, 1 and 2. Between two successive non-A
letters, the distance modulo three determines the second letter.
The proof checks a local invariant of a single cell, then applies it
to any number of cells, including the moving boundary of the scan.
-/

namespace SmallMachine1494Gap

open SmallMachineSlow SmallMachineGrowth

/-- Before reading a letter, the clock is the distance from the last non-A
letter modulo three. Initially no such letter has been seen. -/
abbrev Clock := Option State

private def inc (s : State) : State := ⟨(s.val + 1) % 3, by omega⟩

private def allows (i : Clock) (q : State) : Bool :=
  q == 0 || i == none || i == some q

private def advance (i : Clock) (q : State) : Clock :=
  if q = 0 then i.map inc else some 1

def Valid : Clock → List State → Prop
  | _, [] => True
  | i, q :: qs => allows i q ∧ Valid (advance i q) qs

instance decValid (i : Clock) : (w : List State) → Decidable (Valid i w)
  | [] => isTrue trivial
  | a :: w => by
    rw [Valid]
    have := decValid (advance i a) w
    infer_instance

/-- Input and output clocks across a cell holding b. If the cell holds 0,
the output clock, when defined, is one tick ahead of the input clock.
If it holds 1, the output clock, when defined, reads 1. -/
private def related (i o : Clock) (b : Bit) : Bool :=
  o == none || o == (if b = 0 then i.map inc else some 1)

private theorem cell :
    ∀ (i o : Clock) (b : Bit) (q : State), related i o b → allows i q →
      allows o (next 1494 q b) ∧
      related (advance i q) (advance o (next 1494 q b)) (low (out 1494 q b)) := by
  simp only [Option.forall]
  decide +kernel

private theorem valid_feed (qs : List State) (i o : Clock) (b : Nat)
    (h : Valid i qs) (rel : related i o (low b)) : Valid o (feed 1494 qs b).1 := by
  induction qs generalizing i o b with
  | nil => trivial
  | cons q qs ih =>
    rw [Valid] at h
    obtain ⟨ho, step⟩ := cell i o (low b) q rel h.1
    exact ⟨ho, ih _ _ _ h.2 step⟩

/-- A single column preserves validity even without starting another tick. -/
theorem Valid.feed {qs : List State} (h : Valid none qs) (b : Nat) :
    Valid none (SmallMachineGrowth.feed 1494 qs b).1 :=
  valid_feed qs none none b h (by simp [related])

private theorem feed_last (qs : List State) (b : Nat) :
    (feed 1494 (qs ++ [0]) b).1 =
      (feed 1494 qs b).1 ++ [next 1494 0 (low (feed 1494 qs b).2)] := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append, feed, ih]

private theorem valid_append_zero (i : Clock) (qs : List State) (h : Valid i qs) :
    Valid i (qs ++ [0]) := by
  induction qs generalizing i with
  | nil => exact ⟨by simp [allows], trivial⟩
  | cons q qs ih => exact ⟨h.1, ih _ h.2⟩

/-- Above the input the cell starts at zero and a new A is appended. -/
theorem valid_raw (w : List State) (hw : Valid none w) :
    Valid none ((feed 1494 w 0).1 ++ [0]) :=
  valid_append_zero _ _ (valid_feed _ none none 0 hw (by simp [related]))

/-- The staggered stack omits the final A, which enters when the last
scanner starts. One step consumes the preceding column with that A. -/
theorem valid_start (x n : Nat) : Valid none (start 1494 x n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [start, ← feed_last]
    exact valid_feed _ none none _ (valid_append_zero _ _ ih) (by simp [related])

theorem valid_column (x n : Nat) : Valid none (start 1494 x n ++ [0]) :=
  valid_append_zero _ _ (valid_start x n)

private theorem skip (k : Nat) (v : List State) (i : State)
    (h : Valid (some i) (List.replicate k 0 ++ v)) :
    Valid (some ⟨(i.val + k) % 3, by omega⟩) v := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Valid] at h
    have step := ih (inc i) h.2
    have eq : ((inc i).val + k) % 3 = (i.val + k.succ) % 3 := by
      simp only [inc, Nat.mod_add_mod]
      omega
    simpa only [eq] using step

/-- A run of k letters A separates two marked ticks by k+1. The
second mark is exactly that distance modulo three, hence nonzero. -/
theorem Valid.gap {i : Clock} (u v : List State) (q r : State) (k : Nat)
    (h : Valid i (u ++ q :: (List.replicate k 0 ++ r :: v)))
    (hq : q ≠ 0) (hr : r ≠ 0) :
    ((k + 1) % 3 = 1 ∧ r = 1) ∨ ((k + 1) % 3 = 2 ∧ r = 2) := by
  induction u generalizing i with
  | cons a u ih => exact ih h.2
  | nil =>
    rw [List.nil_append, Valid, advance, if_neg hq] at h
    have first := (skip k _ 1 h.2).1
    simp only [allows, Bool.or_eq_true, beq_iff_eq, hr, Option.some.injEq,
      reduceCtorEq, false_or] at first
    have eq := congrArg Fin.val first
    change (1 + k) % 3 = r.val at eq
    rw [Nat.add_comm] at eq
    rw [eq]
    exact (by decide +kernel : ∀ a : State, a ≠ 0 →
      (a.val = 1 ∧ a = 1) ∨ (a.val = 2 ∧ a = 2)) r hr

/-- The gap rule holds for each pair of consecutive non-A states in
the actual scanner list of every input and at every width. -/
theorem gap_rule {x n : Nat} {u v : List State} {q r : State} {k : Nat}
    (h : start 1494 x n = u ++ q :: (List.replicate k 0 ++ r :: v))
    (hq : q ≠ 0) (hr : r ≠ 0) :
    ((k + 1) % 3 = 1 ∧ r = 1) ∨ ((k + 1) % 3 = 2 ∧ r = 2) := by
  have ok := valid_start x n
  rw [h] at ok
  exact ok.gap u v q r k hq hr

def marked (s : State) : Bool := decide (s ≠ 0)

private theorem decode {i : Clock} {u v : List State}
    (hu : Valid i u) (hv : Valid i v)
    (mask : u.map marked = v.map marked)
    (first : i = none → u.find? marked = v.find? marked) : u = v := by
  unfold marked at mask first
  induction u generalizing i v with
  | nil => simpa using mask.symm
  | cons q qs ih =>
    cases v with
    | nil => simp at mask
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at mask
      have same : q = r := by
        by_cases z : q = 0
        · symm
          simpa [z] using mask.1.symm
        have nz : r ≠ 0 := by simpa [z] using mask.1.symm
        cases i with
        | none => simpa [List.find?, z, nz] using first rfl
        | some i =>
          have ok := And.intro hu.1 hv.1
          simp [allows, z, nz] at ok
          exact ok.1.symm.trans ok.2
      subst r
      refine congrArg (List.cons q) (ih hu.2 hv.2 mask.2 ?_)
      intro h
      by_cases z : q = 0
      · simp [advance, z] at h
        simpa [List.find?, z] using first h
      · simp [advance, z] at h

/-- In a column the locations of the marks and the value of the first
mark determine all remaining letters. -/
theorem start_eq_of_marks {x y n : Nat}
    (mask : (start 1494 x n).map marked = (start 1494 y n).map marked)
    (first : (start 1494 x n).find? marked = (start 1494 y n).find? marked) :
    start 1494 x n = start 1494 y n :=
  decode (valid_start x n) (valid_start y n) mask (fun _ => first)

end SmallMachine1494Gap
