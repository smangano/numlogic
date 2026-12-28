import SmallMachinePermutation

/-!
# No escape witness at 11 using the transition counts of a three-state reader

For every binary transition table on states 0,1,2 starting in state 0,
and either direction of reading, even an arbitrary predicate of the final
state and all six exact edge counts cannot separate 16 from 11 while
being closed under the real tick. States can be unused.

The proof alternates ticks with replacements by a word of equal summary.
Replacements are logical implications about the candidate set. They are
not steps in the real orbit.
-/
namespace SmallMachine11286Counts
open SmallMachineSlow
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- A forward invariant separating these consecutive points would suffice. -/
theorem escape_of_separator (L : Nat → Prop) (start : L 16) (avoid : ¬L 11)
    (closed : ∀ x, L x → L (tick 11286 x)) : Escapes 11286 11 := by
  apply (SmallMachinePermutation.escapes_iff (.inl rfl) 11).mpr
  have h (n : Nat) : L (run 11286 11 (n+1)) := by
    induction n with
    | zero => exact (show 16 = run 11286 11 1 by decide +kernel) ▸ start
    | succ n ih => exact closed _ ih
  rintro (_|n) hn he
  · omega
  exact avoid (he ▸ h n)

abbrev Table := State → Bit → State
abbrev Edge := State × Bit

def digits (x : Nat) : List Bit :=
  if x = 0 then [] else low x :: digits (x/2)
termination_by x
decreasing_by omega

def trace (g : Table) (s : State) : List Bit → State × List Edge
  | [] => (s, [])
  | b :: bs =>
    let tail := trace g (g s b) bs
    (tail.1, (s,b) :: tail.2)

def summary (g : Table) (msb : Bool) (x : Nat) : State × (Edge → Nat) :=
  let w := digits x
  let r := trace g 0 (if msb then w.reverse else w)
  (r.1, fun e => r.2.count e)

private def same (g : Table) (m : Bool) (x y : Nat) : Bool :=
  let u := summary g m x
  let v := summary g m y
  decide (u.1 = v.1 ∧ ∀ s : State, ∀ b : Bit, u.2 (s,b) = v.2 (s,b))

private theorem sound {g : Table} {m : Bool} {x y : Nat} (h : same g m x y) :
    summary g m x = summary g m y := by
  unfold same at h
  obtain ⟨head,cnt⟩ := of_decide_eq_true h
  exact Prod.ext head (funext fun ⟨s,b⟩ => cnt s b)

-- An entry (n,y) advances by n ticks, then substitutes y.
private def check (g : Table) (m : Bool) (last : Nat) (x : Nat) :
    List (Nat × Nat) → Bool
  | [] => decide (run 11286 x last = 11)
  | (n,y) :: ps => same g m (run 11286 x n) y && check g m last y ps

theorem transfer (g : Table) (m : Bool) (L : Nat → Prop)
    (respects : ∀ x y, summary g m x = summary g m y → L x → L y)
    (closed : ∀ x, L x → L (tick 11286 x)) (last : Nat) (x : Nat)
    (ps : List (Nat × Nat)) (valid : check g m last x ps) (start : L x) : L 11 := by
  have advance (a n : Nat) (ha : L a) : L (run 11286 a n) := by
    induction n with
    | zero => exact ha
    | succ n ih => exact closed _ ih
  induction ps generalizing x with
  | nil =>
    simp only [check, decide_eq_true_eq] at valid
    exact valid ▸ advance x last start
  | cons p ps ih =>
    rcases p with ⟨n,y⟩
    simp only [check, Bool.and_eq_true] at valid
    exact ih y valid.2 (respects _ _ (sound valid.1) (advance x n start))

private def paths : List (List (Nat × Nat) × Nat) := [
  ([(7,61)],6),
  ([(4,20)],3),
  ([(3,46),(3,118)],9),
  ([(6,41)],7),
  ([(6,52),(1,120),(2,60),(2,30)],2),
  ([(7,59)],5),
  ([(2,48),(3,40),(6,56)],4),
  ([(6,42),(4,35),(6,113)],8),
  ([(2,34),(3,113)],8),
  ([(1,17),(2,50),(3,33),(1,56)],4),
  ([(6,49),(3,41)],7),
  ([(2,34),(3,116),(1,60),(2,30)],2),
  ([(7,62),(1,116),(1,60),(2,30)],2),
  ([(1,20)],3),
  ([(1,17),(1,22),(2,56)],4),
  ([(2,48),(4,39),(1,56)],4),
  ([(3,51),(1,67),(1,73),(2,56)],4),
  ([(1,17),(2,44),(1,80),(3,60),(2,30)],2),
  ([(3,51),(1,70),(2,151),(2,77),(1,118)],9),
  ([(6,56)],4),
  ([(3,60),(2,30)],2),
  ([(7,62),(3,56)],4),
  ([(8,69),(1,118)],9),
  ([(3,45),(5,73),(1,118)],9),
  ([(3,45),(2,73),(2,56)],4),
  ([(3,51),(1,70),(1,85)],11),
  ([(3,51),(1,112),(4,29)],1),
  ([(3,60),(3,21),(2,56)],4),
  ([(8,70),(1,75),(5,30)],2),
  ([(8,84),(2,60),(2,30)],2),
  ([(2,33),(2,67),(1,112),(4,30)],2),
  ([(2,33),(2,76),(2,58),(1,29)],1),
  ([(2,34),(2,98),(1,169),(2,118)],9),
  ([(2,40),(2,46),(3,122),(2,56)],4),
  ([(6,44),(1,72),(2,40),(3,30)],2),
  ([(3,45),(1,112),(2,39),(1,56)],4),
  ([(3,53),(2,109),(3,77),(2,41)],7),
  ([(8,76),(1,116),(1,60),(2,30)],2),
  ([(10,236),(2,116),(1,58),(1,29)],1),
  ([(1,17),(2,52),(5,120),(2,58),(1,29)],1),
  ([(1,17),(2,52),(1,75),(2,33),(1,56)],4),
  ([(2,34),(1,53),(1,93),(1,109),(1,41)],7),
  ([(3,60),(1,46),(4,169),(2,115),(1,56)],4),
  ([(1,17),(6,174),(1,243),(1,217),(2,109),(1,56)],4)]

private def test (g : Table) (m : Bool) :=
  paths.any fun p => check g m p.2 16 p.1

private def mk (a b c d e f : State) : Table := fun s x =>
  if s = 0 then (if x = 0 then a else b)
  else if s = 1 then (if x = 0 then c else d)
  else if x = 0 then e else f

private theorem complete (g : Table) :
    mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) = g := by
  funext s x
  have cases : ∀ s : State, s = 0 ∨ s = 1 ∨ s = 2 := by decide
  have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases cases s with rfl|rfl|rfl <;> rcases bit x with rfl|rfl <;> rfl

private theorem all_checked :
    ∀ a b c d e f : State, ∀ m : Bool, test (mk a b c d e f) m = true := by
  decide +kernel

theorem forced_return (g : Table) (m : Bool) (L : Nat → Prop)
    (respects : ∀ x y, summary g m x = summary g m y → L x → L y)
    (closed : ∀ x, L x → L (tick 11286 x)) (start : L 16) : L 11 := by
  have h := all_checked (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) m
  rw [complete] at h
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  exact transfer g m L respects closed p.2 16 p.1 hp start

end SmallMachine11286Counts
