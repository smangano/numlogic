import SmallMachine1494BoundaryInvariant

/-!
# Four possible runs of disagreements below an equal column

Claude's four-pattern argument (MESSAGE_BOARD.md, 26 December 2026,
21:32 UTC). Two periodic columns of 1494 agree one level higher. If
each has two lower columns, the only possible maximal runs of
disagreements are a, aa, ab and aba. No restriction is placed on the
starting states below the two levels, nor on the number of ticks.

A cell records the entering state and **emitted** bit. The input is
obtained by decoding it. The finite checks below concern individual
cells of the scanner. Periods and run lengths are handled symbolically.
-/

namespace SmallMachine1494Swap
open SmallMachine1494BoundaryInvariant
open SmallMachineSlow (State Bit)

/-- Two levels of history, with arbitrary entering states at the bottom. -/
def TwoBelow (c : Column) : Prop := ∃ z, up (up z) = c

/-- A against C over input zero, in either order. -/
def SwapA (x y : Cell) : Prop :=
  (x = (0,0) ∧ y = (2,1)) ∨ (x = (2,1) ∧ y = (0,0))

/-- B against C over input one, in either order. -/
def SwapB (x y : Cell) : Prop :=
  (x = (1,0) ∧ y = (2,0)) ∨ (x = (2,0) ∧ y = (1,0))

instance (x y : Cell) : Decidable (SwapA x y) := by unfold SwapA; infer_instance
instance (x y : Cell) : Decidable (SwapB x y) := by unfold SwapB; infer_instance

/-- The first disagreement is at t. Each alternative ends in agreement. -/
def Run (c d : Column) (t : Nat) : Prop :=
  SwapA (c t) (d t) ∧
  (c (t+1) = d (t+1) ∨
    (SwapA (c (t+1)) (d (t+1)) ∧ c (t+2) = d (t+2)) ∨
    (SwapB (c (t+1)) (d (t+1)) ∧ c (t+2) = d (t+2)) ∨
    (SwapB (c (t+1)) (d (t+1)) ∧ SwapA (c (t+2)) (d (t+2)) ∧ c (t+3) = d (t+3)))

instance (c d : Column) (t : Nat) : Decidable (Run c d t) := by unfold Run; infer_instance

variable {c d : Column}

private theorem repeats_mul {p : Nat} (r : Repeats c p) (m : Nat) :
    Repeats c (p*m) := by
  induction m with
  | zero => intro t; rw [Nat.mul_zero, Nat.add_zero]
  | succ m ih => intro t; rw [Nat.mul_succ, ← Nat.add_assoc, r, ih]

/-- A common time displacement allows the two columns to be read across
the circular seam, even when their given periods differ. -/
private theorem delay (cc : Cyclic c) (cd : Cyclic d) (n : Nat) :
    ∃ m, n ≤ m ∧ Repeats c m ∧ Repeats d m := by
  obtain ⟨p,hp,r⟩ := cc
  obtain ⟨q,hq,s⟩ := cd
  exact ⟨p*q*n, Nat.le_mul_of_pos_left n (Nat.mul_pos hp hq),
    by rw [Nat.mul_assoc]; exact repeats_mul r _,
    by rw [Nat.mul_comm p, Nat.mul_assoc]; exact repeats_mul s _⟩

/-- Equality one level up fixes the common input and next state. -/
theorem alternatives (cc : Cyclic c) (cd : Cyclic d) (e : up c = up d) (t : Nat) :
    c t = d t ∨ SwapA (c t) (d t) ∨ SwapB (c t) (d t) := by
  obtain ⟨m,gt,r,s⟩ := delay cc cd 1
  have input : decode (c (t+m-1+1)) = decode (d (t+m-1+1)) :=
    congrArg Prod.snd (congrFun e (t+m-1))
  rw [show t+m-1+1 = t+m by omega,r,s] at input
  have table : ∀ (q r : State) (x y : Bit), decode (q,x) = decode (r,y) →
      M.next q (decode (q,x)) = M.next r (decode (r,y)) →
      (q,x) = (r,y) ∨ SwapA (q,x) (r,y) ∨ SwapB (q,x) (r,y) := by decide +kernel
  exact table (c t).1 (d t).1 (c t).2 (d t).2 input (congrArg Prod.fst (congrFun e t))

/-- At the higher column, B requires the preceding emission to be 1
and C requires it to be 0. -/
private def Linked (c : Column) : Prop :=
  ∀ t, ((c (t+1)).1 = 1 → (c t).2 = 1) ∧ ((c (t+1)).1 = 2 → (c t).2 = 0)

private theorem linked_up (c : Column) : Linked (up c) := by
  have table : ∀ (q : State) (x : Bit),
      (M.next q x = 1 → x = 1) ∧ (M.next q x = 2 → x = 0) := by decide +kernel
  exact fun t => table (c (t+1)).1 (decode (c (t+1)))

private theorem linked (h : TwoBelow c) : Linked c := by
  obtain ⟨z,rfl⟩ := h
  exact linked_up _

/-- After an A/C swap, any continuing disagreement puts C on the
opposite track. In particular consecutive A/C swaps reverse orientation. -/
theorem change_side (hc : TwoBelow c) (hd : TwoBelow d) (t : Nat)
    (a : SwapA (c t) (d t))
    (more : SwapA (c (t+1)) (d (t+1)) ∨ SwapB (c (t+1)) (d (t+1))) :
    ((c t).1 = 2 ↔ (d (t+1)).1 = 2) ∧ ((d t).1 = 2 ↔ (c (t+1)).1 = 2) := by
  have left := (linked hc t).2
  have right := (linked hd t).2
  rcases a with ⟨x,y⟩ | ⟨x,y⟩ <;>
    rcases more with (⟨u,v⟩ | ⟨u,v⟩) | (⟨u,v⟩ | ⟨u,v⟩) <;>
    simp [x,y,u,v] at left right ⊢

/-- With two lower levels, a transition from A to C forces A over zero
one tick before the A. This is where the extra level is needed. -/
theorem before_AC (hc : TwoBelow c) (t : Nat)
    (hA : (c (t+1)).1 = 0) (hC : (c (t+2)).1 = 2) : c t = (0,0) := by
  obtain ⟨z,rfl⟩ := hc
  let w := up z
  have L : Linked w := linked_up z
  -- The lower state at t+2 must be B.
  have B : (w (t+2)).1 = 1 := by
    have table : ∀ (q : State) (x : Bit), M.next q x = 2 → q = 1 := by decide +kernel
    exact table _ (decode (w (t+2))) hC
  -- The preceding emission is 1 and the upward state is A.
  -- Only C scanning zero has both properties.
  have C : w (t+1) = (2,1) := by
    have table : ∀ (q : State) (e : Bit), M.next q (decode (q,e)) = 0 →
        e = 1 → (q,e) = (2,1) := by decide +kernel
    exact table (w (t+1)).1 (w (t+1)).2 hA ((L (t+1)).1 B)
  have zero := (L t).2 (congrArg Prod.fst C)
  have table : ∀ (q : State) (e : Bit), e = 0 →
      M.next q (decode (q,e)) = 0 := by decide +kernel
  change up w t = _
  rw [up,C,table _ _ zero]
  rfl

/-- A B/C difference can only follow an A/C difference. -/
theorem before_b (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (t : Nat) (b : SwapB (c (t+1)) (d (t+1))) :
    SwapA (c t) (d t) := by
  have ne : (c t).2 ≠ (d t).2 := by
    rcases b with ⟨x,y⟩ | ⟨x,y⟩
    · rw [(linked hc t).1 (congrArg Prod.fst x), (linked hd t).2 (congrArg Prod.fst y)]
      decide
    · rw [(linked hc t).2 (congrArg Prod.fst x), (linked hd t).1 (congrArg Prod.fst y)]
      decide
  rcases alternatives cc cd e t with h | a | h
  · exact (ne (congrArg Prod.snd h)).elim
  · exact a
  · rcases h with ⟨x,y⟩ | ⟨x,y⟩ <;> exact (ne (by rw [x,y])).elim

private theorem before_long_ordered (hc : TwoBelow c) (hd : TwoBelow d)
    (cc : Cyclic c) (cd : Cyclic d) (e : up c = up d) (t : Nat)
    (x : c (t+1) = (0,0)) (y : d (t+1) = (2,1)) (ne : c (t+2) ≠ d (t+2)) :
    c t = (0,0) ∧ d t = (0,0) := by
  have notC : (d (t+2)).1 ≠ 2 := by
    intro c2
    have h := (linked hd (t+1)).2 c2
    rw [y] at h
    contradiction
  have cC : (c (t+2)).1 = 2 := by
    rcases (alternatives cc cd e (t+2)).resolve_left ne with
      (⟨_,hr⟩ | ⟨hl,_⟩) | (⟨_,hr⟩ | ⟨hl,_⟩)
    · exact (notC (congrArg Prod.fst hr)).elim
    · exact congrArg Prod.fst hl
    · exact (notC (congrArg Prod.fst hr)).elim
    · exact congrArg Prod.fst hl
  have first := before_AC hc t (congrArg Prod.fst x) cC
  have second := (linked hd t).2 (congrArg Prod.fst y)
  refine ⟨first,?_⟩
  rcases alternatives cc cd e t with eq | (⟨_,r⟩ | ⟨l,_⟩) | (⟨l,_⟩ | ⟨l,_⟩)
  · exact eq.symm.trans first
  · rw [r] at second; contradiction
  all_goals rw [l] at first; contradiction

/-- Whenever an A/C difference is followed by a second difference,
the two preceding cells must both be A over zero. -/
theorem before_long (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (t : Nat)
    (a : SwapA (c (t+1)) (d (t+1))) (ne : c (t+2) ≠ d (t+2)) :
    c t = (0,0) ∧ d t = (0,0) := by
  rcases a with ⟨x,y⟩ | ⟨x,y⟩
  · exact before_long_ordered hc hd cc cd e t x y ne
  · exact (before_long_ordered hd hc cd cc e.symm t y x (Ne.symm ne)).symm

theorem SwapA.ne {x y : Cell} (a : SwapA x y) : x ≠ y := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem SwapB.ne {x y : Cell} (b : SwapB x y) : x ≠ y := by
  rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem last_a (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (t : Nat)
    (ne : c t ≠ d t) (a : SwapA (c (t+1)) (d (t+1))) :
    c (t+2) = d (t+2) := by
  apply Classical.byContradiction
  intro more
  obtain ⟨x,y⟩ := before_long hc hd cc cd e t a more
  exact ne (x.trans y.symm)

/-- No four successive disagreements, including across a period boundary.
If positions 1 and 2 of a four-tick word both disagree, an a at either
one needs agreement on the left or the right. A b at 2 forces an a at 1. -/
theorem no_four (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (t : Nat) : ∃ i < 4, c (t+i) = d (t+i) := by
  by_cases h : c t = d t
  · exact ⟨0,by decide,h⟩
  by_cases i : c (t+1) = d (t+1)
  · exact ⟨1,by decide,i⟩
  rcases alternatives cc cd e (t+2) with eq | a | b
  · exact ⟨2,by decide,eq⟩
  · exact ⟨3,by decide,last_a hc hd cc cd e (t+1) i a⟩
  · exact ⟨2,by decide,last_a hc hd cc cd e t h (before_b hc hd cc cd e (t+1) b)⟩

/-- Any maximal disagreement run is a, aa, ab or aba. The preceding
agreement can be the final tick of a period and the run can cross the seam. -/
theorem classify (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (t : Nat) (before : c t = d t)
    (start : c (t+1) ≠ d (t+1)) : Run c d (t+1) := by
  have first : SwapA (c (t+1)) (d (t+1)) := by
    rcases (alternatives cc cd e (t+1)).resolve_left start with a | b
    · exact a
    · exact ((before_b hc hd cc cd e t b).ne before).elim
  refine ⟨first,?_⟩
  rcases alternatives cc cd e (t+2) with eq | a | b
  · exact Or.inl eq
  · exact Or.inr (Or.inl ⟨a,last_a hc hd cc cd e (t+1) start a⟩)
  · apply Or.inr
    apply Or.inr
    rcases alternatives cc cd e (t+3) with eq | a | b'
    · exact Or.inl ⟨b,eq⟩
    · exact Or.inr ⟨b,a,last_a hc hd cc cd e (t+2) b.ne a⟩
    · exact Or.inl ⟨b,last_a hc hd cc cd e (t+1) start (before_b hc hd cc cd e (t+2) b')⟩

/-- On a pair of distinct columns there is at least one actual start.
In particular the classification cannot hold vacuously by disagreement
at every tick. -/
theorem exists_run (hc : TwoBelow c) (hd : TwoBelow d) (cc : Cyclic c) (cd : Cyclic d)
    (e : up c = up d) (ne : c ≠ d) : ∃ t, c t = d t ∧ Run c d (t+1) := by
  obtain ⟨i,_,eq⟩ := no_four hc hd cc cd e 0
  apply Classical.byContradiction
  intro h
  have tail (k : Nat) : c (i+k) = d (i+k) := by
    induction k with
    | zero => simpa using eq
    | succ k ih =>
      apply Classical.byContradiction
      intro diff
      exact h ⟨i+k,ih,classify hc hd cc cd e (i+k) ih diff⟩
  obtain ⟨m,le,r,s⟩ := delay cc cd i
  apply ne
  funext t
  have same := tail (t+m-i)
  rwa [Nat.add_sub_of_le (show i ≤ t+m by omega),r,s] at same

end SmallMachine1494Swap
