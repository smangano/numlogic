import SmallMachine1494Free

/-!
# Which controlled paths on 1494 admit an extra low bit?

At each tick the projected path chooses A or B. A lift must realize the
whole path with one extra low bit carried between ticks. Its own control
may be different. Encode each step by twice the current parity plus the
branch bit (0 = A, 1 = B). The only forbidden factors for one lift,
with either initial bit, are 31, 101 and 201.
-/

namespace SmallMachine1494Lift
open SmallMachineSlow SmallMachine1494Free

abbrev Tag := Fin 4

def state (b : Bit) : State := ⟨b.val, by omega⟩
def tag (v b : Bit) : Tag := ⟨2*v.val + b.val, by omega⟩

/-- Rows of the two-state relation, indexed by tag. -/
def link (t : Tag) (a d : Bit) : Bool :=
  if t == 0 then a == 0 || d == 0
  else if t == 1 then a == 1 && d == 1
  else if t == 2 then d == 1
  else d == 0

private theorem hf : Flushes 1494 := by decide +kernel

private theorem branch (x : Nat) (a : Bit) (q : State) :
    g q (2*x + a.val) = scan 1494 (next 1494 q a) x := by
  rw [g_eq, show low (2*x + a.val) = a by apply Fin.ext; simp [low],
    show (2*x+a.val)/2 = x by omega]

private theorem emission (q : State) (x : Nat) :
    scan 1494 q x % 2 = out 1494 q (low x) := by
  rw [scan_step hf]
  have : out 1494 q (low x) < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The next states for one common input bit are distinguishable
on the very next emission, for either value of that next bit. -/
private theorem equal_high (q r : State) (x : Nat) :
    g q x = g r x ↔ next 1494 q (low x) = next 1494 r (low x) := by
  rw [g_eq, g_eq]
  constructor
  · intro h
    have e := congrArg (fun z : Nat => z%2) h
    simp only [emission] at e
    exact (by decide +kernel : ∀ (s t : State) (v w : Bit),
      out 1494 (next 1494 s v) w = out 1494 (next 1494 t v) w →
      next 1494 s v = next 1494 t v) q r _ _ e
  · intro h; rw [h]

private theorem edge (q : State) (x : Nat) (a b d : Bit) :
    2*g (state b) x + d.val = g q (2*x+a.val) ↔
    next 1494 (next 1494 q a) (low x) = next 1494 (state b) (low x) ∧
    out 1494 (next 1494 q a) (low x) = d.val := by
  rw [branch, ← equal_high, ← emission]
  unfold g
  omega

theorem link_iff (x : Nat) (a b d : Bit) :
    Step (2*x+a.val) (2*g (state b) x + d.val) ↔
    link (tag (low x) b) a d = true := by
  rw [Step, edge, edge]
  exact (by decide +kernel : ∀ v a b d : Bit,
    ((next 1494 (next 1494 0 a) v = next 1494 (state b) v ∧
      out 1494 (next 1494 0 a) v = d.val) ∨
     (next 1494 (next 1494 1 a) v = next 1494 (state b) v ∧
      out 1494 (next 1494 1 a) v = d.val)) ↔ link (tag v b) a d = true) _ _ _ _

def labels (x : Nat) : List Bit → List Tag
  | [] => []
  | b :: bs => tag (low x) b :: labels (g (state b) x) bs

/-- A lift chooses one bit per vertex, shared by adjacent edges. -/
def Lift (x : Nat) : List Bit → Bit → Prop
  | [], _ => True
  | b :: bs, a => ∃ d : Bit, Step (2*x+a.val) (2*g (state b) x + d.val) ∧
      Lift (g (state b) x) bs d

/-- Suffix classification. 1 means begins with 1, 2 means begins
with 01, 0 means neither. -/
def headClass (t : Tag) (s : Fin 3) : Fin 3 :=
  if t == 1 then 1 else if t == 0 && s == 1 then 2 else 0

def shape : List Tag → Fin 3
  | [] => 0
  | t :: ts => headClass t (shape ts)

/-- Does t introduce 31, 101 or 201 at the front? -/
def bad (t : Tag) (s : Fin 3) : Bool :=
  (t == 3 && s == 1) || ((t == 1 || t == 2) && s == 2)

def Avoid : List Tag → Prop
  | [] => True
  | t :: ts => Avoid ts ∧ bad t (shape ts) = false

def allowed (s : Fin 3) (a : Bit) : Bool :=
  if s == 1 then a == 1 else if s == 2 then a == 0 else true

private theorem update : ∀ (t : Tag) (s : Fin 3) (a : Bit),
    (∃ d : Bit, link t a d = true ∧ allowed s d = true) ↔
    bad t s = false ∧ allowed (headClass t s) a = true := by decide +kernel

theorem lift_iff (x : Nat) (bs : List Bit) (a : Bit) :
    Lift x bs a ↔ Avoid (labels x bs) ∧ allowed (shape (labels x bs)) a = true := by
  induction bs generalizing x a with
  | nil => simp [Lift, labels, Avoid, shape, allowed]
  | cons b bs ih =>
    simp only [Lift, link_iff, ih, labels, Avoid, shape]
    by_cases h : Avoid (labels (g (state b) x) bs)
    · simp only [h, true_and, update]
    · simp [h]

theorem exists_lift (x : Nat) (bs : List Bit) :
    (∃ a, Lift x bs a) ↔ Avoid (labels x bs) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ((lift_iff x bs a).mp ha).1
  · intro h
    obtain ⟨a,ok⟩ := (by decide +kernel : ∀ s : Fin 3, ∃ a : Bit,
      allowed s a = true) (shape (labels x bs))
    exact ⟨a,(lift_iff x bs a).mpr ⟨h,ok⟩⟩

/-- The projected path 1,0,0,0,1 lifts to 2,0,0,1,3.
A second lift would need one extra pair of bits at every vertex
of the original path. None of the 4^5 possible choices works. -/
theorem once_only :
    Step 1 0 ∧ Step 0 0 ∧ Step 0 1 ∧
    Step 2 0 ∧ Step 0 1 ∧ Step 1 3 ∧
    ¬ ∃ a b c d e : Fin 4,
      Step (4+a.val) b.val ∧ Step b.val c.val ∧
      Step c.val d.val ∧ Step d.val (4+e.val) := by decide +kernel

end SmallMachine1494Lift
