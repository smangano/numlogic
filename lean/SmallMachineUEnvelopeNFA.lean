import SmallMachineUFromEnvelope

/-!
# Allow the finite-state checker the same nondeterminism

A direct subset construction on the same padded tracks. This rules
out a finite checker even when it can guess a marker.
-/
namespace SmallMachineU.EnvelopeLower

structure NFA (α : Type) (q : Nat) where
  start : Fin q → Prop
  step : Fin q → Option α → Option Bool → Fin q → Prop
  final : Fin q → Prop

namespace NFA
variable {α : Type} {q : Nat}

def path (D : NFA α q) (s : Fin q) : List α → List Bool → Prop
  | [], [] => D.final s
  | a::w, [] => ∃ t, D.step s (some a) none t ∧ D.path t w []
  | [], b::z => ∃ t, D.step s none (some b) t ∧ D.path t [] z
  | a::w, b::z => ∃ t, D.step s (some a) (some b) t ∧ D.path t w z
termination_by w z => w.length + z.length

def Accepts (D : NFA α q) (w : List α) (x : Nat) : Prop :=
  ∃ s, D.start s ∧ D.path s w (bits x)

private def has (z : Fin (2^q)) (s : Fin q) := z.val.testBit s.val = true

private theorem represent (p : Fin q → Prop) :
    ∃ z : Fin (2^q), ∀ i, has z i ↔ p i := by
  induction q with
  | zero => exact ⟨⟨0,by decide⟩,fun i => Fin.elim0 i⟩
  | succ q ih =>
    classical
    obtain ⟨z,hz⟩ := ih (fun i => p i.succ)
    let b := if p 0 then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> omega
    refine ⟨⟨2*z.val+b,by rw [Nat.pow_succ]; omega⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change (2*z.val+b).testBit 0 = true ↔ _
      rw [Nat.testBit_zero,decide_eq_true_eq]
      by_cases h : p 0
      · simp [b,h]
      simp [b,h]
    | succ j =>
      change (2*z.val+b).testBit j.val.succ = true ↔ p j.succ
      rw [Nat.testBit_succ,show (2*z.val+b)/2 = z.val by omega]
      exact hz j

private noncomputable def pack (p : Fin q → Prop) := Classical.choose (represent p)
private theorem mem_pack (p : Fin q → Prop) (i : Fin q) :
    has (pack p) i ↔ p i := Classical.choose_spec (represent p) i

variable (D : NFA α q)

noncomputable def subset : DFA α (2^q) where
  init := pack D.start
  step z a b := pack fun t => ∃ s, has z s ∧ D.step s a b t
  final z := ∃ s, has z s ∧ D.final s

private theorem link (z : Fin (2^q)) (a : Option α) (b : Option Bool) (P : Fin q → Prop) :
    (∃ t, has (D.subset.step z a b) t ∧ P t) ↔
    (∃ s, has z s ∧ ∃ t, D.step s a b t ∧ P t) := by
  simp only [subset,mem_pack]
  exact ⟨fun ⟨t,⟨s,h,e⟩,p⟩ => ⟨s,h,t,e,p⟩,fun ⟨s,h,t,e,p⟩ => ⟨t,⟨s,h,e⟩,p⟩⟩

private theorem scan_iff (z : Fin (2^q)) (w : List α) (u : List Bool) :
    D.subset.final (scan D.subset z w u) ↔ ∃ s, has z s ∧ D.path s w u := by
  induction w generalizing z u with
  | nil =>
    induction u generalizing z with
    | nil => simp only [path]; rfl
    | cons b u ih =>
      change D.subset.final (scan D.subset (D.subset.step z none (some b)) [] u) ↔ _
      rw [ih]
      simp only [path]
      exact D.link _ _ _ _
  | cons a w ih =>
    cases u with
    | nil =>
      have eq : scan D.subset z (a::w) [] =
          scan D.subset (D.subset.step z (some a) none) w [] := by
        cases w <;> rfl
      rw [eq,ih]
      simp only [path]
      exact D.link _ _ _ _
    | cons b u =>
      rw [scan,ih]
      simp only [path]
      exact D.link _ _ _ _

theorem subset_iff (w : List α) (x : Nat) :
    D.subset.Accepts w x ↔ D.Accepts w x := by
  rw [DFA.Accepts,scan_iff,Accepts]
  simp only [subset,mem_pack]

theorem impossible : ¬ Certifies D.Accepts := by
  intro h
  have eq : D.subset.Accepts = D.Accepts := funext fun w => funext fun x =>
    propext (D.subset_iff w x)
  apply Envelope.separation.2 _ _ D.subset
  rwa [eq]

end NFA
end SmallMachineU.EnvelopeLower
