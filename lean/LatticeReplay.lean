import LatticeReduced

/-!
# Independent replay of a signed fixed-period catalog

The partition contains no trusted solver state. Each split recreates both
children, active first. A job recomputes its entire subtree. A seal needs
an immediate proof at this node. Holes invalidate the whole manifest.
-/
namespace Lattice2465.Replay

structure Config where
  p : Nat
  a : Nat
  bound : Nat
  reps : List (List Int)

inductive Plan where
  | split (active even : Plan)
  | job
  | seal
  | hole

def Plan.ready : Plan → Bool
  | .hole => false
  | .split x y => x.ready && y.ready
  | _ => true

/-- A uniform partition, mainly for running independent controls. -/
def partition : Nat → Plan
  | 0 => .job
  | k+1 => let sub := partition k; .split sub sub

structure Label where
  origin : Int
  value : Int
  bits : Nat
  eligible : Bool

def initial (m : Nat) : List Label :=
  (List.range m).map fun (j : Nat) =>
    let x := -((j : Int)+1)
    ⟨x, x, 0, true⟩

/-- Evaluate the two constant thresholds without taking powers for
every odd row. For other parameters use the original inequality. -/
def oddOK (a p y : Nat) : Bool :=
  if a == 53 && p == 84 then decide (160 ≤ y)
  else if a == 65 && p == 103 then decide (22 ≤ y)
  else decide (3^(a-1) ≤ (3^a - 2^p) * y)

theorem oddOK_iff (a p y : Nat) :
    oddOK a p y = true ↔ 3^(a-1) ≤ (3^a - 2^p) * y := by
  unfold oddOK
  split
  · next h =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [decide_eq_true_eq, Nat.reduceSub, Nat.reducePow]
    omega
  split
  · next h =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [decide_eq_true_eq, Nat.reduceSub, Nat.reducePow]
    omega
  simp

def keep (c : Config) (even : Bool) (r : Label) : Bool :=
  r.value % 2 == 0 || (!even && oddOK c.a c.p r.value.natAbs)

def move (c : Config) (t b : Nat) (even : Bool) (r : Label) : Label :=
  let v := branchVal even r.value
  let bits := if even then r.bits else r.bits*2 + (r.value % 2).toNat
  let eligible := r.eligible && decide
    ((v.natAbs ^ c.a <<< (c.a*t)) ≤ (r.origin.natAbs ^ c.a <<< (c.p*b)))
  ⟨r.origin, v, bits, eligible⟩

def top : List Label → Nat
  | [] => 0
  | r :: rs => max (if r.eligible then r.origin.natAbs else 0) (top rs)

def advance (c : Config) (t b : Nat) (even : Bool) (rs : List Label) : List Label :=
  let moved := (rs.filter (keep c even)).map (move c t b even)
  let upper := top moved
  moved.filter fun r => decide (r.origin.natAbs ≤ upper)

def bits : List Label → Nat
  | [] => 0
  | r :: rs => r.bits ||| bits rs

def covers (b : Nat) (rs : List Label) : Bool :=
  let wanted := 2^b - 1
  (bits rs &&& wanted) == wanted

def live (c : Config) (fuel t b : Nat) (rs : List Label) : Bool :=
  decide (b ≤ c.a ∧ c.a ≤ b + fuel ∧ (t = 1 → 0 < b)) &&
  rs.any (·.eligible) && covers b rs

/-- Every compatible subset must be checked against the original signed
map. At a terminal node with too many labels we fail closed. -/
def leaf (c : Config) (b : Nat) (rs : List Label) : Bool :=
  decide (rs.length ≤ 12) && (selections rs).all fun sub =>
    !sub.any (·.eligible) || !covers b sub ||
      NegativeSearch.accepted c.p c.reps (sub.map (·.origin))

-- Keep the launches outside the short-circuiting conjunction. Otherwise
-- the compiler can sink the second spawn beneath the first result test.
@[noinline] private def join (x y : Task Bool) : Bool := x.get && y.get

def both (plan : Plan) (active even : Plan → Bool) : Bool :=
  match plan with
  | .job => active .job && even .job
  | .split l r =>
    join (Task.spawn fun _ => active l) (Task.spawn fun _ => even r)
  | _ => false

def check (c : Config) : Nat → Plan → Nat → Nat → List Label → Bool
  | 0, _, t, b, rs => !live c 0 t b rs || leaf c b rs
  | fuel+1, plan, t, b, rs =>
    !live c (fuel+1) t b rs ||
    (if rs.length ≤ 6 then leaf c b rs else
      both plan
        (fun l => check c fuel l (t+1) (b+1) (advance c (t+1) (b+1) false rs))
        (fun r => check c fuel r (t+1) b (advance c (t+1) b true rs)))

def verify (c : Config) (plan : Plan) : Bool :=
  plan.ready && ValidReps c.p c.reps &&
    check c c.p plan 0 0 (initial c.bound)

end Lattice2465.Replay
