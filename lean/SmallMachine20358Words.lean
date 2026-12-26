import SmallMachineGrowth

/-!
# Why the two-bit test on table 20358 needs a reachability condition

Two eight-letter products agree on all four whole-integer probes but
give different answers on 4. A cell of 20358 cannot emit CC or CBA.
In particular the second product cannot occur even inside a column.
-/

namespace SmallMachine20358
open SmallMachineGrowth SmallMachineSlow

/-- BABBABBA, read in tick order. -/
def left8 : List State := [1,0,1,1,0,1,1,0]

/-- BABBBBCC, read in tick order. -/
def right8 : List State := [1,0,1,1,1,1,2,2]

theorem words_tie :
    ∀ t < 4, stack 20358 left8 t = stack 20358 right8 t := by
  have check : ∀ t : Fin 4, stack 20358 left8 t.val = stack 20358 right8 t.val :=
    by decide +kernel
  exact fun t ht => check ⟨t, ht⟩

theorem words_split :
    stack 20358 left8 4 = 4751 ∧ stack 20358 right8 4 = 4775 := by
  decide +kernel

private theorem feed_final (w : List State) (b : Nat) :
    (feed 20358 (w ++ [0]) b).1 =
      (feed 20358 w b).1 ++ [next 20358 0 (low (feed 20358 w b).2)] := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [List.cons_append, feed, ih]

/-- C leaves the cell holding zero. From zero there is no C, and
emitting B leaves one. From one there is no A. -/
theorem feed_forbidden (w p s : List State) (b : Nat) :
    (feed 20358 w b).1 ≠ p ++ 2 :: 2 :: s ∧
    (feed 20358 w b).1 ≠ p ++ 2 :: 1 :: 0 :: s := by
  induction p generalizing w b with
  | cons q p ih =>
    cases w with
    | nil => simp [feed]
    | cons a w =>
      have h := ih w (out 20358 a (low b))
      simp only [feed, List.cons_append, ne_eq, List.cons.injEq]
      exact ⟨fun e => h.1 e.2, fun e => h.2 e.2⟩
  | nil =>
    have c : ∀ (a : State) (i : Bit), next 20358 a i = 2 → out 20358 a i = 0 :=
      by decide +kernel
    have z : ∀ a : State, next 20358 a 0 ≠ 2 ∧
        (next 20358 a 0 = 1 → out 20358 a 0 = 1) := by decide +kernel
    have o : ∀ a : State, next 20358 a 1 ≠ 0 := by decide +kernel
    rcases w with _ | ⟨a, _ | ⟨d,w⟩⟩
    · simp [feed]
    · simp [feed]
    simp only [feed, List.nil_append, ne_eq, List.cons.injEq]
    constructor
    · rintro ⟨ha, hd, _⟩
      rw [c _ _ ha] at hd
      exact (z d).1 hd
    · rintro ⟨ha, hd, hw⟩
      rw [c _ _ ha] at hd hw
      rw [show low 0 = 0 by rfl, (z d).2 hd] at hw
      cases w with
      | nil => contradiction
      | cons r w => exact o r (List.cons.inj hw).1

theorem column_forbidden (x n : Nat) (p s : List State) :
    start 20358 x n ≠ p ++ 2 :: 2 :: s ∧
    start 20358 x n ≠ p ++ 2 :: 1 :: 0 :: s := by
  cases n with
  | zero => simp [start]
  | succ n =>
    rw [start, ← feed_final]
    exact feed_forbidden _ _ _ _

theorem no_right8 (x n : Nat) (p s : List State) :
    start 20358 x n ≠ p ++ right8 ++ s := by
  rw [List.append_assoc]
  have h := (column_forbidden x n (p ++ [1,0,1,1,1,1]) s).1
  rw [List.append_assoc] at h
  exact h

/-- To send CBB and finish with zero requires receiving BCC on one. -/
private theorem source_cc (p v : List State) (b : Nat)
    (e : feed 20358 p b = (v ++ [2,1,1], 0)) :
    ∃ u, p = u ++ [2,2] := by
  induction v generalizing p b with
  | cons a v ih =>
    cases p with
    | nil => simp [feed] at e
    | cons q p =>
      simp only [feed, List.cons_append, Prod.mk.injEq, List.cons.injEq] at e
      obtain ⟨u, h⟩ := ih p (out 20358 q (low b)) (Prod.ext e.1.2 e.2)
      exact ⟨q :: u, by rw [h]; rfl⟩
  | nil =>
    rcases p with _ | ⟨a, _ | ⟨d, _ | ⟨r, _ | ⟨q, p⟩⟩⟩⟩
    · simp [feed] at e
    · simp [feed] at e
    · simp [feed] at e
    · have table : ∀ (a d r : State) (i : Bit),
          feed 20358 [a,d,r] i.val = ([2,1,1], 0) →
          a = 1 ∧ d = 2 ∧ r = 2 ∧ i = 1 := by decide +kernel
      have same : low (low b).val = low b := Fin.ext (Nat.mod_mod _ _)
      obtain ⟨_, rfl, rfl, _⟩ := table a d r (low b) (by
        rw [feed, same]
        exact e)
      exact ⟨[a], rfl⟩
    · simp [feed] at e

/-- An actual parent cannot supply the CC required for this ending. -/
theorem no_cbb_zero {x n : Nat} {p s : List State}
    (hp : start 20358 x n = p ++ s) (b : Bit) (h : (feed 20358 p b.val).2 = 0)
    (v : List State) : (feed 20358 p b.val).1 ≠ v ++ [2,1,1] := by
  intro e
  obtain ⟨u, rfl⟩ := source_cc p v b.val (Prod.ext e h)
  exact (column_forbidden x n u s).1 (by simpa using hp)

end SmallMachine20358
