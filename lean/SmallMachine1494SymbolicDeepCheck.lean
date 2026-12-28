import SmallMachine1494SymbolicDeepTable

/-!
# Sparse simulation of one extra unrestricted lift

Each row records a child state, a parent state and the bit shared with
the next column. Four indices suggest rows for the two child controls
and the two possible next bits. A transition to the dead child state
can be omitted because such a run never becomes live again.

The generator supplies indices, not proof assumptions. The checker
reads every index back and compares all three fields of its target.
-/

namespace SmallMachine1494Symbolic.Deep
open SmallMachineSlow SmallMachine1494Lift

abbrev Step := Nat → Tag → Nat

/-- A packed simulation row begins with two state numbers and one carry
bit. After optional padding it stores four indices, one per control
and next bit. The checker verifies every lookup using the same layout. -/
structure Layout where
  stateBits : Nat
  firstIndex : Nat
  indexBits : Nat

namespace Layout

variable (fmt : Layout)

private def childState (z : Nat) := z % (2^fmt.stateBits)
private def parentState (z : Nat) := (z >>> fmt.stateBits) % (2^fmt.stateBits)
private def carry (z : Nat) := (z >>> (2*fmt.stateBits)) % 2

private def atIndex (rows : Nat → Nat) (n i q p : Nat) (r : Bit) : Bool :=
  i < n && childState fmt (rows i) == q && parentState fmt (rows i) == p && carry fmt (rows i) == r.val

private def edge (child parent : Step) (cd : Nat) (rows : Nat → Nat) (n z : Nat)
    (t : Tag) (d : Bit) : Bool :=
  let offset := fmt.firstIndex + fmt.indexBits * (2 * (t.val % 2) + d.val)
  let idx := (z >>> offset) % (2^fmt.indexBits)
  let q := child (childState fmt z) t
  q == cd || atIndex fmt rows n idx q (parent (parentState fmt z) (projectTag t d)) d

def safe (child parent : Step) (cd pd : Nat) (rows : Nat → Nat) (n i : Nat) : Bool :=
  let z := rows i
  let both := fun t => edge fmt child parent cd rows n z t 0 && edge fmt child parent cd rows n z t 1
  parentState fmt z != pd && (if carry fmt z == 0 then both 0 && both 1 else both 2 && both 3)

private theorem split_eq {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  rwa [Bool.and_eq_true] at h

private theorem edge_ok {child parent : Step} {cd pd : Nat} {rows : Nat → Nat}
    {n i : Nat} (h : safe fmt child parent cd pd rows n i = true)
    (t : Tag) (d : Bit) (eq : carry fmt (rows i) = (parity t).val) :
    edge fmt child parent cd rows n (rows i) t d = true := by
  let test := edge fmt child parent cd rows n (rows i)
  have both : test t 0 = true ∧ test t 1 = true := by
    simp only [safe, Bool.and_eq_true, eq] at h
    have e := h.2
    rcases (by decide +kernel : ∀ s : Tag, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) t with
      rfl | rfl | rfl | rfl
    · exact (split_eq (split_eq e).1)
    · exact (split_eq (split_eq e).2)
    · exact (split_eq (split_eq e).1)
    · exact (split_eq (split_eq e).2)
  rcases (by decide +kernel : ∀ b : Bit, b = 0 ∨ b = 1) d with rfl | rfl
  · exact both.1
  · exact both.2

private theorem stays_dead {child : Step} {cd : Nat}
    (dead : ∀ t, child cd t = cd) (w : List Tag) : w.foldl child cd = cd := by
  induction w with
  | nil => rfl
  | cons t w ih => simpa only [List.foldl_cons,dead] using ih

def starts (rows : Nat → Nat) (n : Nat) : Bool :=
  atIndex fmt rows n 0 0 0 0 && atIndex fmt rows n 1 0 0 1

theorem simulate {child parent : Step} {cd pd : Nat} {rows : Nat → Nat}
    {n : Nat} (start : starts fmt rows n = true) (dead : ∀ t, child cd t = cd)
    (check : ∀ i, i < n → safe fmt child parent cd pd rows n i = true)
    (v : List Tag) (r : Bit) : v.foldl child 0 ≠ cd → (project v r).foldl parent 0 ≠ pd := by
  have init (b : Bit) : atIndex fmt rows n b.val 0 0 b = true := by
    rcases (by decide +kernel : ∀ a : Bit, a = 0 ∨ a = 1) b with rfl | rfl
    · exact (split_eq start).1
    · exact (split_eq start).2
  suffices aux : ∀ i q p, atIndex fmt rows n i q p (initial v r) = true →
      v.foldl child q ≠ cd → (project v r).foldl parent p ≠ pd from
    aux _ 0 0 (init _)
  induction v with
  | nil =>
    intro i q p mem _
    simp only [atIndex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at mem
    have live := (split_eq (check i mem.1.1.1)).1
    exact mem.1.2 ▸ bne_iff_ne.mp live
  | cons t ts ih =>
    intro i q p mem live
    simp only [atIndex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at mem
    have a := edge_ok fmt (check i mem.1.1.1) t (initial ts r) mem.2
    rw [edge, mem.1.1.2, mem.1.2, Bool.or_eq_true, beq_iff_eq] at a
    rcases a with h | h
    · rw [List.foldl_cons,h,stays_dead dead] at live
      exact False.elim (live rfl)
    · exact ih _ _ _ h live

end Layout

/-- The original layout for levels seven through twelve. -/
abbrev compact : Layout := ⟨12, 32, 16⟩

abbrev safe := Layout.safe compact
abbrev starts := Layout.starts compact

theorem simulate {child parent : Step} {cd pd : Nat} {rows : Nat → Nat}
    {n : Nat} (start : starts rows n = true) (dead : ∀ t, child cd t = cd)
    (check : ∀ i, i < n → safe child parent cd pd rows n i = true)
    (v : List Tag) (r : Bit) : v.foldl child 0 ≠ cd → (project v r).foldl parent 0 ≠ pd := by
  exact Layout.simulate compact start dead check v r

def batch (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (lo+n) && batch f lo n

theorem checked {f : Nat → Bool} {lo n : Nat} (h : batch f lo n = true) :
    ∀ i, lo ≤ i → i < lo+n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    intro i l u
    by_cases eq : i = lo+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 i l (by omega)

def RangeChecked (f : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem join {f : Nat → Bool} {l m h : Nat} (left : RangeChecked f l m)
    (right : RangeChecked f m h) : RangeChecked f l h := by
  intro i lower upper
  by_cases before : i < m
  · exact left i lower before
  · exact right i (by omega) upper

end SmallMachine1494Symbolic.Deep
