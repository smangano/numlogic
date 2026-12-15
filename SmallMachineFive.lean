import SmallMachineToyMinimal

/-!
# Classifying the five-state case with a growing odd branch

Assume exact halving, strict increase on every odd input and distinct
emitted bits at the three states reached by reading 1, 10 and 100 in
order of scanning. There are only two binary choices left in the rows.
The first fixes the value at 1, either 2 or 3. The second selects the
destination when the last of the three states reads 1.

The outputs of the start state are discarded. All four other states
are named by the transitions approaching them, independently of the
original numbering.
-/

namespace SmallMachineFive
open SmallMachineSlow SmallMachineToyMinimal

variable (m : Machine 5)

def D := m.dest m.B 0
def E := m.dest (D m) 0

def Invertible : Prop :=
  m.emit m.B 0 ≠ m.emit m.B 1 ∧
  m.emit (D m) 0 ≠ m.emit (D m) 1 ∧
  m.emit (E m) 0 ≠ m.emit (E m) 1

structure Rows (flip jump : Bool) : Prop where
  copy : ∀ b, m.dest m.I b = m.I ∧ m.emit m.I b = b.val
  b0 : m.emit m.B 0 = flip.toNat
  b1 : m.dest m.B 1 = m.B ∧ m.emit m.B 1 = (!flip).toNat
  d0 : m.emit (D m) 0 = 1
  d1 : m.dest (D m) 1 = m.B ∧ m.emit (D m) 1 = 0
  e0 : m.dest (E m) 0 = E m ∧ m.emit (E m) 0 = 0
  e1 : m.dest (E m) 1 = (if jump then m.B else D m) ∧ m.emit (E m) 1 = 1

private def Expands (q : Fin 5) : Prop := ∀ x, 2*x ≤ m.value q x

private theorem follow {q : Fin 5} (h : Expands m q) (b : Bit) :
    Expands m (m.dest q b) := by
  intro x
  have := m.bit q b
  have t := h (2*x+b.val)
  rw [m.step] at t
  omega

private structure Frame : Prop where
  copy : ∀ x, m.value m.I x = x
  start_one : 4 ≤ m.value m.start 1
  start_two : m.value m.start 2 < 4
  Bbound : ∀ x, 2*x+2 ≤ m.value m.B x
  Dbound : ∀ x, 2*x+1 ≤ m.value (D m) x
  Ebound : Expands m (E m)
  chain : m.value (E m) 0 < m.value (D m) 0 ∧ m.value (D m) 0 < m.value m.B 0

private theorem B_zero (x : Nat) :
    m.value m.B (2*x) = m.emit m.B 0 + 2*m.value (D m) x := m.step m.B 0 x

private theorem D_zero (x : Nat) :
    m.value (D m) (2*x) = m.emit (D m) 0 + 2*m.value (E m) x := m.step (D m) 0 x

private theorem frame (half : ∀ x, m.tick (2*x) = x)
    (grow : ∀ x, 2*x+1 < m.tick (2*x+1)) : Frame m := by
  have copy := identity m half
  have bb (x : Nat) : 2*x+2 ≤ m.value m.B x := by
    have e : m.tick (2*x+1) = m.value m.B x := branch m 1 x
    have := grow x
    omega
  have db (x : Nat) : 2*x+1 ≤ m.value (D m) x := by
    have e := bb (2*x)
    rw [B_zero] at e
    have := m.bit m.B 0
    omega
  refine ⟨copy, ?_, ?_, bb, db, follow m (q := D m) (fun x => Nat.le_of_succ_le (db x)) 0, ?_⟩
  · have e : m.value m.start 1 = m.emit m.start 1 + 2*m.value m.B 0 := m.step m.start 1 0
    have := bb 0
    omega
  · have e : m.value m.start 2 = m.emit m.start 0 + 2*m.value m.I 1 := m.step m.start 0 1
    have := m.bit m.start 0
    rw [copy] at e
    omega
  · have e := B_zero m 0
    have f := D_zero m 0
    have := db 0
    simp only [Nat.mul_zero] at e f
    omega

def name (i : Fin 5) : Fin 5 :=
  if i = 0 then m.start else if i = 1 then m.I else
  if i = 2 then m.B else if i = 3 then D m else E m

private theorem named (h : Frame m) :
    Function.Injective (name m) ∧ Function.Surjective (name m) := by
  have ai : m.start ≠ m.I := by
    have := h.start_one
    intro e
    rw [e, h.copy] at this
    omega
  have sep (q : Fin 5) (gt : 4 ≤ m.value q 2) : q ≠ m.start ∧ q ≠ m.I := by
    have := h.start_two
    constructor
    · intro e; rw [e] at gt; omega
    · intro e; rw [e,h.copy] at gt; omega
  obtain ⟨ba,bi⟩ := sep m.B (by have := h.Bbound 2; omega)
  obtain ⟨da,di⟩ := sep (D m) (by have := h.Dbound 2; omega)
  obtain ⟨ea,ei⟩ := sep (E m) (h.Ebound 2)
  have ch := h.chain
  have ed : E m ≠ D m := by intro e; rw [e] at ch; omega
  have eb : E m ≠ m.B := by intro e; rw [e] at ch; omega
  have db : D m ≠ m.B := by intro e; rw [e] at ch; omega
  constructor
  · intro x y eq
    have cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases cases x with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases y with rfl|rfl|rfl|rfl|rfl <;>
        simp [name,ai,ba,bi,da,di,ea,ei,ed,eb,db, Ne.symm ai,Ne.symm ba,Ne.symm bi,
          Ne.symm da,Ne.symm di,Ne.symm ea,Ne.symm ei,Ne.symm ed,Ne.symm eb,Ne.symm db] at eq ⊢
  · intro q
    have : q = m.start ∨ q = m.I ∨ q = m.B ∨ q = D m ∨ q = E m := by omega
    rcases this with e|e|e|e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
    · exact ⟨2,e.symm⟩
    · exact ⟨3,e.symm⟩
    · exact ⟨4,e.symm⟩

theorem name_bijection (half : ∀ x, m.tick (2*x) = x)
    (grow : ∀ x, 2*x+1 < m.tick (2*x+1)) :
    Function.Injective (name m) ∧ Function.Surjective (name m) :=
  named m (frame m half grow)

private theorem all_states (h : Frame m) (q : Fin 5) :
    q = m.start ∨ q = m.I ∨ q = m.B ∨ q = D m ∨ q = E m := by
  obtain ⟨i, rfl⟩ := (named m h).2 q
  have cases : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;> simp [name]

private theorem three_states (h : Frame m) (q : Fin 5) (exp : Expands m q) :
    q = m.B ∨ q = D m ∨ q = E m := by
  rcases all_states m h q with rfl|rfl|h'
  · have := exp 2
    have := h.start_two
    omega
  · have e := exp 1
    rw [h.copy] at e
    omega
  · exact h'

private theorem identity_rows (h : Frame m) (b : Bit) :
    m.dest m.I b = m.I ∧ m.emit m.I b = b.val := by
  have e := m.step m.I b 1
  rw [h.copy] at e
  have := m.bit m.I b
  have eq : m.value (m.dest m.I b) 1 = 1 := by omega
  refine ⟨?_, by omega⟩
  rcases all_states m h (m.dest m.I b) with hs|hi|hb|hd|he
  · rw [hs] at eq; have := h.start_one; omega
  · exact hi
  · rw [hb] at eq; have := h.Bbound 1; omega
  · rw [hd] at eq; have := h.Dbound 1; omega
  · rw [he] at eq; have := h.Ebound 1; omega

/-- The last zero successor has to stay in E. This forces the zero-tail
values of E and D to be 0 and 1. In B the value is 2 plus the emitted bit. -/
private theorem zero_rows (h : Frame m) :
    (m.dest (E m) 0 = E m ∧ m.emit (E m) 0 = 0) ∧
    m.emit (D m) 0 = 1 ∧ m.value (E m) 0 = 0 ∧
    m.value (D m) 0 = 1 ∧ m.value m.B 0 = m.emit m.B 0 + 2 := by
  have ez : m.value (E m) 0 = m.emit (E m) 0 + 2*m.value (m.dest (E m) 0) 0 :=
    m.step (E m) 0 0
  have ee : m.dest (E m) 0 = E m := by
    have := h.chain
    rcases three_states m h _ (follow m h.Ebound 0) with hb|hd|he
    · rw [hb] at ez; omega
    · rw [hd] at ez; omega
    · exact he
  rw [ee] at ez
  have d := D_zero m 0
  have b := B_zero m 0
  simp only [Nat.mul_zero] at d b
  have := h.Dbound 0
  have := m.bit (D m) 0
  exact ⟨⟨ee,by omega⟩,by omega,by omega,by omega,by omega⟩

private theorem one_rows (h : Frame m) (inv : Invertible m) :
    m.dest m.B 1 = m.B ∧ m.emit m.B 1 + m.emit m.B 0 = 1 ∧
    (m.dest (D m) 1 = m.B ∧ m.emit (D m) 1 = 0) ∧
    (m.dest (E m) 1 = m.B ∨ m.dest (E m) 1 = D m) ∧ m.emit (E m) 1 = 1 := by
  obtain ⟨⟨_,e0⟩, d0, ev, dv, _⟩ := zero_rows m h
  have high (q : Fin 5) (exp : Expands m q) (v : 4 ≤ m.value q 1) :
      m.dest q 1 = m.B := by
    have s : m.value q 1 = m.emit q 1 + 2*m.value (m.dest q 1) 0 := m.step q 1 0
    have := m.bit q 1
    rcases three_states m h _ (follow m exp 1) with hb|hd|he
    · exact hb
    · rw [hd] at s; omega
    · rw [he] at s; omega
  obtain ⟨bi,di,ei⟩ := inv
  have d1 : m.emit (D m) 1 = 0 := by have := m.bit (D m) 1; omega
  have db : m.dest (D m) 1 = m.B := by
    apply high _ (fun x => by have := h.Dbound x; omega)
    have s : m.value (D m) 1 = m.emit (D m) 1 + 2*m.value (m.dest (D m) 1) 0 :=
      m.step (D m) 1 0
    have := h.Dbound 1
    omega
  have bb : m.dest m.B 1 = m.B :=
    high _ (fun x => by have := h.Bbound x; omega) (h.Bbound 1)
  have := m.bit m.B 0
  have := m.bit m.B 1
  have := m.bit (E m) 1
  refine ⟨bb, by omega, ⟨db,d1⟩, ?_, by omega⟩
  rcases three_states m h _ (follow m h.Ebound 1) with hb|hd|he
  · exact Or.inl hb
  · exact Or.inr hd
  · have s : m.value (E m) 1 = m.emit (E m) 1 + 2*m.value (m.dest (E m) 1) 0 :=
      m.step (E m) 1 0
    rw [he] at s
    have := h.Ebound 1
    omega

theorem four (half : ∀ x, m.tick (2*x) = x) (grow : ∀ x, 2*x+1 < m.tick (2*x+1))
    (inv : Invertible m) : ∃ flip jump, Rows m flip jump := by
  have h := frame m half grow
  obtain ⟨er, d0, _⟩ := zero_rows m h
  obtain ⟨bb, bits, dr, choice, e1⟩ := one_rows m h inv
  have flip_exists : ∃ f : Bool, m.emit m.B 0 = f.toNat := by
    have := m.bit m.B 0
    by_cases z : m.emit m.B 0 = 0
    · exact ⟨false,z⟩
    · exact ⟨true,show m.emit m.B 0 = 1 by omega⟩
  obtain ⟨f, hf⟩ := flip_exists
  have hf' : m.emit m.B 1 = (!f).toNat := by
    cases f <;> simp at hf ⊢ <;> omega
  have jump_exists : ∃ j : Bool, m.dest (E m) 1 = if j then m.B else D m := by
    rcases choice with hb|hd
    · exact ⟨true,hb⟩
    · exact ⟨false,hd⟩
  obtain ⟨j,hj⟩ := jump_exists
  exact ⟨f,j,identity_rows m h,hf,⟨bb,hf'⟩,d0,dr,er,hj,e1⟩

theorem two (half : ∀ x, m.tick (2*x) = x) (grow : ∀ x, 2*x+1 < m.tick (2*x+1))
    (inv : Invertible m) (one : m.tick 1 = 2) : Rows m false false ∨ Rows m false true := by
  obtain ⟨f,j,r⟩ := four m half grow inv
  have b0 : m.value m.B 0 = 2 := (branch m 1 0).symm.trans one
  have v := (zero_rows m (frame m half grow)).2.2.2.2
  rw [b0,r.b0] at v
  cases f
  · cases j
    · exact Or.inl r
    · exact Or.inr r
  · contradiction

end SmallMachineFive
