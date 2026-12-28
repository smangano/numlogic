import OELGrouping
import OELGroupingCycles

/-!
# Joint transitions witnessed by one input

Take f to be the tuple of reader labels. An edge requires a single input
for the whole tuple. Consecutive edges need only agree on the intermediate
label, so a closed walk need not come from a periodic orbit.
-/

namespace OELGrouping.Joint
open SmallMachineSlow (tick)
open Cycles

variable {V : Type}

/-- Excess gain over the proposed rate a/b, scaled by b. -/
def Edge (c : Nat) (f : Nat → V) (a b : Int) (s : V) (w : Int) (t : V) : Prop :=
  ∃ x, f x = s ∧ f (tick c x) = t ∧ w = b * gain c x - a

variable {c : Nat} {f : Nat → V} {a b : Int}

/-- A certified factor potential also bounds every joint transition. -/
theorem project {n : Nat} {g : Graph n} {d : Int} {p : Fin n → Int}
    (π : V → Fin n) (h : Tracks c g (fun x => π (f x))) (cert : Certificate g a b d p) :
    Potential (Edge c f a b) (fun s => p (π s)) := by
  rintro _ _ _ ⟨x, rfl, rfl, rfl⟩
  obtain ⟨step, move⟩ := h x
  have bound := (cert.2 _).2 _ step
  rw [move] at bound
  dsimp only at bound ⊢
  omega

/-- The four inputs can be different. Their labels close the walk.
Any rate a/b with positive b bounding its mean must be at least 1/4. -/
theorem quarter (h : NoPositiveCycle (Edge c f a b)) (x y z u : Nat)
    (links : f (tick c x) = f y ∧ f (tick c y) = f z ∧
      f (tick c z) = f u ∧ f (tick c u) = f x)
    (moves : gain c x = 1 ∧ gain c y = 1 ∧ gain c z = 1 ∧ gain c u = -2) :
    b ≤ 4 * a := by
  have e (i j : Nat) (link : f (tick c i) = f j) :
      Edge c f a b (f i) (b * gain c i - a) (f j) := ⟨i, rfl, link, rfl⟩
  obtain ⟨xy, yz, zu, ux⟩ := links
  have bound := h (.cons (e x y xy) (.cons (e y z yz)
    (.cons (e z u zu) (.cons (e u x ux) (.nil _)))))
  obtain ⟨gx, gy, gz, gu⟩ := moves
  rw [gx, gy, gz, gu] at bound
  omega

end OELGrouping.Joint
