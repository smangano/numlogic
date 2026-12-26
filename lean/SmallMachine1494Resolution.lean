/-!
# Kernel replay for the two finite-window contradictions

Each literal is a bit in one of two natural numbers. A proof line chains
binary resolutions. A bad pivot just keeps a premise. The only acceptance
condition is derivation of the empty clause.
-/

namespace SmallMachine1494Resolution

structure Clause where
  pos : Nat
  neg : Nat

def lit (i : Nat) (b : Bool) : Clause :=
  if b then ⟨2^i,0⟩ else ⟨0,2^i⟩

def join (c d : Clause) : Clause := ⟨c.pos ||| d.pos, c.neg ||| d.neg⟩

def Holds (f : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ f i = true) ∨ (c.neg.testBit i = true ∧ f i = false)

variable {f : Nat → Bool} {c d : Clause}

@[simp] theorem holds_lit (f : Nat → Bool) (i : Nat) (b : Bool) :
    Holds f (lit i b) ↔ f i = b := by
  cases b <;> simp [Holds, lit, Nat.testBit_two_pow]

@[simp] theorem holds_join (f : Nat → Bool) (c d : Clause) :
    Holds f (join c d) ↔ Holds f c ∨ Holds f d := by
  simp only [Holds, join, Nat.testBit_or, Bool.or_eq_true, or_and_right,
    exists_or]
  simp only [or_assoc, or_left_comm]

private def cut (c d : Clause) (p : Nat) : Clause :=
  if c.pos.testBit p && d.neg.testBit p then
    ⟨(c.pos ^^^ 2^p) ||| d.pos, c.neg ||| (d.neg ^^^ 2^p)⟩
  else c

private theorem cut_sound (a : Holds f c) (b : Holds f d) (p : Nat) :
    Holds f (cut c d p) := by
  unfold cut
  split
  · cases h : f p with
    | false =>
      obtain ⟨i,hi⟩ := a
      refine ⟨i,?_⟩
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, Nat.testBit_two_pow]
      rcases hi with ⟨m,y⟩ | ⟨m,y⟩
      · have ne : p ≠ i := by rintro rfl; simp_all
        exact Or.inl ⟨Or.inl (by simp [m,ne]),y⟩
      · exact Or.inr ⟨Or.inl m,y⟩
    | true =>
      obtain ⟨i,hi⟩ := b
      refine ⟨i,?_⟩
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, Nat.testBit_two_pow]
      rcases hi with ⟨m,y⟩ | ⟨m,y⟩
      · exact Or.inl ⟨Or.inr m,y⟩
      · have ne : p ≠ i := by rintro rfl; simp_all
        exact Or.inr ⟨Or.inr (by simp [m,ne]),y⟩
  · exact a

/- Index previously derived clauses by the low bits of the line number.
A missing entry reads an existing premise. The index size affects only
which certificates replay successfully. -/
private inductive Table
| leaf (c : Clause)
| fork (l r : Table)

private def Table.get : Table → Nat → Clause
  | .leaf v, _ => v
  | .fork l r, i => if i % 2 = 0 then l.get (i/2) else r.get (i/2)

private def Table.insert (i : Nat) (v : Clause) : Nat → Table → Table
  | 0, _ => .leaf v
  | n+1, t =>
    let (l,r) := match t with
      | .leaf _ => (t,t)
      | .fork l r => (l,r)
    if i % 2 = 0 then .fork (Table.insert (i/2) v n l) r
    else .fork l (Table.insert (i/2) v n r)

private def Good (f : Nat → Bool) : Table → Prop
  | .leaf v => Holds f v
  | .fork l r => Good f l ∧ Good f r

private theorem get_good {t : Table} (h : Good f t) (i : Nat) : Holds f (t.get i) := by
  induction t generalizing i with
  | leaf => exact h
  | fork l r il ir =>
    simp only [Good] at h
    rw [Table.get]
    split
    · exact il h.1 _
    · exact ir h.2 _

private theorem insert_good (n i : Nat) {v : Clause} {t : Table}
    (a : Holds f v) (h : Good f t) : Good f (Table.insert i v n t) := by
  induction n generalizing i t with
  | zero => exact a
  | succ n ih =>
    cases t with
    | leaf w =>
      simp only [Table.insert]
      split
      · exact And.intro (ih _ h) h
      · exact And.intro h (ih _ h)
    | fork l r =>
      simp only [Good] at h
      simp only [Table.insert]
      split
      · exact And.intro (ih _ h.1) h.2
      · exact And.intro h.1 (ih _ h.2)

variable (src : Nat → Clause)

private def ref (t : Table) (r : Nat) : Clause :=
  if r < 32768 then src r else t.get (r-32768)

/-- Each instruction uses 16 bits for the reference, one for the order
of the premises and nine for the pivot. A sentinel ends the chain. -/
private def chain (t : Table) : Nat → Nat → Clause → Clause
  | 0, _, c => c
  | n+1, z, c =>
    if z ≤ 1 then c else
    let d := ref src t (z % 65536)
    let p := (z / 131072) % 512
    let v := if (z / 65536) % 2 = 0 then cut c d p else cut d c p
    chain t n (z / 67108864) v

private def line (t : Table) (z : Nat) : Clause :=
  chain src t 128 (z / 65536) (ref src t (z % 65536))

private def replay : List Nat → Nat → Table → Clause
  | [], _, _ => src 0
  | z::zs, i, t =>
    let v := line src t z
    if zs.isEmpty then v else replay zs (i+1) (Table.insert i v 12 t)

variable (h : ∀ r, Holds f (src r))

include h in
private theorem ref_good {t : Table} (g : Good f t) (r : Nat) : Holds f (ref src t r) := by
  unfold ref
  split
  · exact h _
  · exact get_good g _

include h in
private theorem chain_good {t : Table} (g : Good f t) (n z : Nat) (a : Holds f c) :
    Holds f (chain src t n z c) := by
  induction n generalizing z c with
  | zero => exact a
  | succ n ih =>
    rw [chain]
    split
    · exact a
    · apply ih
      split
      · exact cut_sound a (ref_good src h g _) _
      · exact cut_sound (ref_good src h g _) a _

include h in
private theorem replay_good (xs : List Nat) (i : Nat) {t : Table} (g : Good f t) :
    Holds f (replay src xs i t) := by
  induction xs generalizing i t with
  | nil => exact h _
  | cons z zs ih =>
    have a : Holds f (line src t z) := chain_good src h g _ _ (ref_good src h g _)
    rw [replay]
    split
    · exact a
    · exact ih _ (insert_good _ _ a g)

/-- Only the final masks matter. A trace need not be well formed for
soundness, as each step always produces a consequence of its inputs. -/
def check (xs : List Nat) : Bool :=
  let r := replay src xs 0 (.leaf (src 0))
  r.pos == 0 && r.neg == 0

include h in
theorem refute {xs : List Nat} (ok : check src xs = true) : False := by
  obtain ⟨i,hi⟩ := replay_good src h xs 0 (t := .leaf (src 0)) (h 0)
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp [ok.1,ok.2] at hi

end SmallMachine1494Resolution
