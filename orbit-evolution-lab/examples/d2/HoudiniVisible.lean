import Std

/-!
D2.5c. Negative certificates for the three failed visible Houdini checks.
A row of the trace gives a source satisfying the entire live set and an input
bit. It need not be reachable. Every inductive subset has to accept the source
and therefore its successor. Remove all atoms false on that successor. Once
a successor violates L ≤ R no inductive subset containing the goal is possible.

Tables come from generated.json and the traces from houdini.json, banks[0].
The claim concerns the 528 visible atoms, with no auxiliary and no length cap.
-/

namespace HoudiniVisible

abbrev Point := Bool × Int × Int
abbrev Tick := Point → Bool → Point
abbrev Atom := Int × Int × Int × Int × Int

def grammar : List Atom :=
  let cs : List Int := [-2, -1, 0, 1, 2]
  let options : List (Int × Int) := [(0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3),
                                       (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)]
  cs.flatMap fun a => cs.flatMap fun b =>
    if a.natAbs = 1 ∨ b.natAbs = 1 then
      ([-1, 0, 1] : List Int).flatMap fun g =>
        options.map fun (m, d) => (g, a, b, m, d)
    else []

def test (p : Point) (atom : Atom) : Bool :=
  let (s, l, r) := p
  let (g, a, b, m, d) := atom
  let v := a*l + b*r
  if g = -1 ∨ g = (if s then 1 else 0) then
    if m = 0 then decide (v ≥ d) else decide (v % m = d)
  else true

def start : Point := (false, 2, 3)

def holds (cs : List Atom) (p : Point) : Prop :=
  p.2.1 ≤ p.2.2 ∧ ∀ c ∈ cs, test p c = true

def proofExists (tick : Tick) : Prop :=
  ∃ cs : List Atom, cs ⊆ grammar ∧ holds cs start ∧
    ∀ p b, holds cs p → holds cs (tick p b)

def rejects (tick : Tick) (live : List Atom) : List (Point × Bool) → Bool
  | [] => false
  | (p, b) :: rest =>
    let q := tick p b
    (decide (p.2.1 ≤ p.2.2) && live.all (test p)) &&
      (if q.2.2 < q.2.1 then true else rejects tick (live.filter (test q)) rest)

theorem obstruction {tick : Tick} {trace : List (Point × Bool)}
    (evidence : rejects tick (grammar.filter (test start)) trace = true) :
    ¬proofExists tick := by
  rintro ⟨cs, sub, initial, step⟩
  have loop : ∀ xs live, rejects tick live xs = true → cs ⊆ live → False := by
    intro xs
    induction xs with
    | nil => simp [rejects]
    | cons pair rest ih =>
      obtain ⟨p, b⟩ := pair
      intro live checked included
      simp only [rejects, Bool.and_eq_true, List.all_eq_true] at checked
      obtain ⟨⟨ok, accepts⟩, tail⟩ := checked
      have next := step p b ⟨of_decide_eq_true ok, fun c hc => accepts c (included hc)⟩
      rw [if_neg (Int.not_lt.mpr next.1)] at tail
      exact ih _ tail fun c hc => List.mem_filter.mpr ⟨included hc, next.2 c hc⟩
  exact loop _ _ evidence fun c hc => List.mem_filter.mpr ⟨sub hc, initial.2 c hc⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem atom_count : grammar.length = 528 := by decide +kernel

def tickM1305 : Tick
  | (false, u, v), false => (true, (-1)*u + (1)*v + (1), (-4)*u + (4)*v + (4))
  | (false, u, v), true => (true, (2)*u + (2)*v + (-8), (2)*u + (2)*v + (-7))
  | (true, u, v), false => (true, (0)*u + (0)*v + (1), (2)*u + (2)*v + (-6))
  | (true, u, v), true => (false, (0)*u + (0)*v + (2), (1)*u + (3)*v + (-7))

theorem noM1305 : ¬proofExists tickM1305 := by
  apply obstruction (trace := [
    ((false, 2, 3), false),
    ((false, 2, 3), true),
    ((true, 2, 3), false),
    ((true, 1, 3), false),
    ((true, 1, 2), false)])
  decide +kernel

def tickM1360 : Tick
  | (false, u, v), false => (true, (-1)*u + (1)*v + (1), (-3)*u + (3)*v + (4))
  | (false, u, v), true => (true, (-1)*u + (1)*v + (2), (-1)*u + (3)*v + (-2))
  | (true, u, v), false => (true, (0)*u + (0)*v + (1), (2)*u + (2)*v + (-6))
  | (true, u, v), true => (false, (1)*u + (1)*v + (-3), (2)*u + (2)*v + (-7))

theorem noM1360 : ¬proofExists tickM1360 := by
  apply obstruction (trace := [
    ((false, 2, 3), true),
    ((true, 3, 5), true),
    ((true, 3, 5), false),
    ((false, 5, 9), true),
    ((false, 8, 15), false),
    ((true, 1, 3), false),
    ((true, 5, 20), true),
    ((true, 1, 2), false)])
  decide +kernel

def tickM1425 : Tick
  | (false, u, v), false => (false, (0)*u + (0)*v + (1), (0)*u + (0)*v + (4))
  | (false, u, v), true => (true, (-1)*u + (1)*v + (2), (1)*u + (3)*v + (-7))
  | (true, u, v), false => (false, (-3)*u + (3)*v + (1), (-4)*u + (4)*v + (4))
  | (true, u, v), true => (true, (2)*u + (2)*v + (-8), (1)*u + (3)*v + (-7))

theorem noM1425 : ¬proofExists tickM1425 := by
  apply obstruction (trace := [
    ((false, 2, 3), false),
    ((false, 2, 3), true),
    ((true, 3, 4), true),
    ((true, 18, 20), true),
    ((true, 11, 17), false),
    ((true, 4, 6), false),
    ((false, 2, 5), true),
    ((false, 4, 9), true),
    ((true, 4, 11), false),
    ((false, 1, 3), true)])
  decide +kernel

end HoudiniVisible
