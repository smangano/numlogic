import SmallMachineUEnvelopeLower
import SmallMachineUEnvelopeRun
import SmallMachineUPeriodic
import CollatzRecodingMath

/-!
# A confinement proof that actually yields termination at the cycle

Both checkers read the canonical low-first word and a name in lockstep.
The positive proof uses finite confinement, then an independent argument
about repeated states. There is no import of SmallMachineUConvergence.
-/
namespace SmallMachineU
open SmallMachineRegular

/-- The same local obligations for either checker. The bound may
depend on the name, with no restriction on its size or computation. -/
def Certifies {α : Type} (R : List α → Nat → Prop) : Prop :=
  (∀ w, ∃ b, ∀ y, R w y → width y ≤ b) ∧
  (∀ w y, R w y → R w (U y)) ∧
  (∀ x, 0 < x → ∃ w, R w x)

namespace Envelope

theorem machine_spec (w : List Unit) (x : Nat) :
    machine.Accepts w x ↔ Cover w.length x := by
  have e : List.replicate w.length () = w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.length_cons,List.replicate_succ,ih]
  exact (congrArg (fun v => machine.Accepts v x) e.symm).to_iff.trans (machine_iff _ x)

theorem certificate : Certifies machine.Accepts := by
  refine ⟨fun w => ⟨w.length,fun y h => cover_width ((machine_spec w y).mp h)⟩,?_,?_⟩
  · intro w y h
    exact (machine_spec _ _).mpr (cover_step ((machine_spec _ _).mp h))
  · intro x hx
    exact ⟨_,(machine_iff _ _).mpr (cover_all hx)⟩

/-- A regular relation cannot meet the same obligations, even if
allowed completely different names and sets. -/
theorem separation :
    Certifies machine.Accepts ∧
    ∀ (α : Type) (q : Nat) (D : EnvelopeLower.DFA α q), ¬ Certifies D.Accepts := by
  refine ⟨certificate,?_⟩
  rintro α q D ⟨finite,closed,all⟩
  exact EnvelopeLower.impossible D finite closed all

theorem envelope_width {x : Nat} (hx : 0 < x) (i : Nat) :
    width (orbit x i) ≤ 2*width x := cover_width (cover_orbit (cover_all hx) i)

theorem mersenne_name (n j : Nat) (h : machine.Accepts (List.replicate j ()) (2^n-1)) :
    2*n ≤ j := by
  have le := cover_width (cover_orbit ((machine_iff _ _).mp h) n)
  rwa [mersenne_width] at le

end Envelope

/-- Any family meeting the three obligations proves eventual entry to
1 for U. This implication uses no deadline or global convergence lemma. -/
theorem Certifies.terminates {α : Type} {R : List α → Nat → Prop} (h : Certifies R)
    {x : Nat} (hx : 0 < x) : ∃ t, orbit x t = 1 := by
  obtain ⟨finite,closed,all⟩ := h
  obtain ⟨w,hxw⟩ := all x hx
  obtain ⟨b,hb⟩ := finite w
  have mem (i : Nat) : R w (orbit x i) := by
    induction i with
    | zero => exact hxw
    | succ i ih => exact closed _ _ ih
  have small (i : Nat) : orbit x i < 2^b := Envelope.lt_of_width_le (hb _ (mem i))
  let f (i : Fin (2^b+1)) : Fin (2^b) := ⟨orbit x i.val,small _⟩
  apply Classical.byContradiction
  intro never
  have order {i j : Nat} (eq : orbit x i = orbit x j) : i ≤ j := by
    apply Nat.le_of_not_gt
    intro lt
    exact never (repetition_hits_one (i:=j) (k:=i-j) hx (by omega)
      (by rw [Nat.add_sub_of_le (by omega : j ≤ i),eq]))
  have inj : Function.Injective f := by
    intro i j e
    have eq : orbit x i.val = orbit x j.val := congrArg Fin.val e
    exact Fin.ext (Nat.le_antisymm (order eq) (order eq.symm))
  have := BooleanMachine.fin_le f inj
  omega

theorem from_envelope {x : Nat} (hx : 0 < x) : ∃ t, orbit x t = 1 :=
  Envelope.certificate.terminates hx

end SmallMachineU
