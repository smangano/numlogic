import SmallMachine1494Lift
import SmallMachine1494FreeRay

/-!
# A sufficient symbolic certificate for 1494 with a free low bit

Each accepted word must have some accepted lift, with waits at zero on
the projected side. The words need not all be paths. Starting with the
genuine word [1], each lift is genuine and at least doubles the endpoint.
This is a conditional result. No existence of such a language is assumed
for the definitions, and no regularity is needed in the implication.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Exchange SmallMachine1494Free
open SmallMachine1494FreeRay SmallMachine1494Lift

/-- A tag gives the parity of the source and the A/B choice, in that order. -/
def parity (t : Tag) : Bit := ⟨t.val / 2, by omega⟩
def choice (t : Tag) : Bit := low t.val

/-- The bit at the start of the remaining word. At the right boundary
the terminal bit r replaces the missing next tag. -/
def initial (v : List Tag) (r : Bit) : Bit :=
  match v with
  | [] => r
  | t :: _ => parity t

/-- The one-sided local rule. The extra bit d belongs to the next vertex. -/
def projectTag (t : Tag) (d : Bit) : Tag :=
  let a := parity t
  let e : Bit := if a = choice t then 0 else 1
  let p : Bit := if e = d then 0 else 1
  tag p (if e = 1 ∧ (a = 1 ∨ p = 1) then 1 else 0)

def project (v : List Tag) (r : Bit) : List Tag :=
  match v with
  | [] => []
  | t :: ts => projectTag t (initial ts r) :: project ts r

/-- A word with correct source parities, interpreted by actual controlled ticks. -/
def Path (x : Nat) (w : List Tag) (z : Nat) : Prop :=
  match w with
  | [] => x = z
  | t :: ts => low x = parity t ∧ Path (g (state (choice t)) x) ts z

/-- Finite scanner check, including the reduction of C to A or B. -/
private theorem table : ∀ (t : Tag) (d p : Bit), p = parity (projectTag t d) →
    next 1494 (next 1494 (state (choice t)) (parity t)) p =
      next 1494 (state (choice (projectTag t d))) p ∧
    out 1494 (next 1494 (state (choice t)) (parity t)) p = d.val := by
  decide +kernel

private theorem edge (x : Nat) (t : Tag) (d : Bit)
    (h : low x = parity (projectTag t d)) :
    g (state (choice t)) (2*x + (parity t).val) =
      2 * g (state (choice (projectTag t d))) x + d.val := by
  obtain ⟨hq,ho⟩ := table t d _ h
  rw [g_eq, show low (2*x + (parity t).val) = parity t by apply Fin.ext; simp [low],
    show (2*x + (parity t).val)/2 = x by omega,
    scan_step (by decide +kernel : Flushes 1494), hq, ho, g_eq, Nat.add_comm]

/-- No realizability assumption on v. Correct labels on the projected path
force the child to be a genuine path with precisely the specified endpoint. -/
theorem lift_path {v : List Tag} {r : Bit} {x z : Nat}
    (h : Path x (project v r) z) :
    Path (2*x + (initial v r).val) v (2*z + r.val) := by
  induction v generalizing x with
  | nil =>
    simp only [project, Path] at h
    subst z
    rfl
  | cons t ts ih =>
    simp only [project, Path] at h
    rw [initial, Path, edge _ _ _ h.1]
    exact ⟨by apply Fin.ext; simp [low], ih h.2⟩

theorem Path.wait {w : List Tag} {z : Nat} (h : Path 0 w z) (d : Nat) :
    Path 0 (List.replicate d 0 ++ w) z := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, Path,
      show g (state (choice 0)) 0 = 0 by decide +kernel]
    exact ⟨rfl, ih⟩

theorem Path.high {x z : Nat} {w : List Tag} (h : Path x w z) (hx : High x) :
    High z := by
  induction w generalizing x with
  | nil => rw [Path] at h; exact h ▸ hx
  | cons t ts ih =>
    rw [Path] at h
    exact ih h.2 (hx.step (admissible _ _))

/-- The zero waits pad the parent. Require the child to start at zero and
allow either terminal bit. Only the base word is required to be genuine. -/
structure Certificate (L : List Tag → Prop) : Prop where
  base : L [1]
  closed : ∀ w, L w → ∃ v d r, L v ∧ initial v r = 0 ∧ project v r = List.replicate d 0 ++ w

variable {L : List Tag → Prop}

theorem Certificate.large (c : Certificate L) (n : Nat) :
    ∃ w z, L w ∧ Path 0 w z ∧ 2^n ≤ z := by
  induction n with
  | zero =>
    refine ⟨[1], 1, c.base, ?_, by decide⟩
    rw [Path, Path]
    exact ⟨rfl, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨w,z,hw,hz,big⟩ := ih
    obtain ⟨v,d,r,hv,h0,proj⟩ := c.closed w hw
    have parent := hz.wait d
    rw [← proj] at parent
    have child := lift_path parent
    rw [h0] at child
    exact ⟨v, 2*z+r.val, hv, child, by rw [Nat.pow_succ]; omega⟩

theorem Certificate.unbounded (c : Certificate L) : Unbounded := by
  intro n
  obtain ⟨_,z,_,h,big⟩ := c.large n
  exact ⟨2*z, h.high high_zero, by omega⟩

/-- The existing finitely branching argument applies to forward controls.
It does not require finite branching of the padded lift relation. -/
theorem Certificate.escape (c : Certificate L) : EscapingControl :=
  escaping_iff.mpr c.unbounded

/-- The three forbidden factors apply even when none of the symbols
in the child word have been checked against an actual orbit. -/
theorem project_avoids (v : List Tag) (r : Bit) :
    Avoid (project v r) ∧ allowed (shape (project v r)) (initial v r) = true := by
  have localRule : ∀ (t : Tag) (d : Bit) (s : Fin 3), allowed s d = true →
      bad (projectTag t d) s = false ∧
      allowed (headClass (projectTag t d) s) (parity t) = true := by decide +kernel
  induction v with
  | nil => simp [project, Avoid, shape, allowed]
  | cons t ts ih =>
    obtain ⟨ok, start⟩ := localRule t _ _ ih.2
    simp only [project, Avoid, shape, initial]
    exact ⟨⟨ih.1, ok⟩, start⟩

private theorem avoid_suffix {w : List Tag} (u : List Tag) (h : Avoid (u ++ w)) :
    Avoid w := by
  induction u with
  | nil => exact h
  | cons t ts ih =>
    rw [List.cons_append, Avoid] at h
    exact ih h.1

theorem Certificate.avoids (c : Certificate L) {w : List Tag} (h : L w) : Avoid w := by
  obtain ⟨v,d,r,_,_,proj⟩ := c.closed w h
  exact avoid_suffix (List.replicate d 0) (proj ▸ (project_avoids v r).1)

theorem Certificate.no31 (c : Certificate L) (u w : List Tag) :
    ¬ L (u ++ 3 :: 1 :: w) := by
  intro h
  have a := avoid_suffix u (c.avoids h)
  rw [Avoid, shape] at a
  exact Bool.noConfusion a.2

theorem Certificate.no101or201 (c : Certificate L) (u w : List Tag) :
    ¬ L (u ++ 1 :: 0 :: 1 :: w) ∧ ¬ L (u ++ 2 :: 0 :: 1 :: w) := by
  constructor <;> intro h
  · have a := avoid_suffix u (c.avoids h)
    rw [Avoid, shape, shape] at a
    exact Bool.noConfusion a.2
  · have a := avoid_suffix u (c.avoids h)
    rw [Avoid, shape, shape] at a
    exact Bool.noConfusion a.2

/-- The path 0,1,3 has labels 12. It lifts a wait followed by 0,1. -/
theorem first_lift : initial [1,2] 1 = 0 ∧ project [1,2] 1 = [0,1] := by
  decide +kernel

end SmallMachine1494Symbolic
