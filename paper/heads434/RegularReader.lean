import DepthBudget

/-!
# Synchronous comparisons as independent-head readers

At each column the reader either consumes both symbols or guesses that
one tape is exhausted. Three phases suffice. Once the reader sees a
missing symbol on a tape, it can never consume another symbol on that
tape. Since acceptance requires consuming both inputs, every successful
guess agrees with the padded synchronous scan.
-/

namespace SmallMachineRank.Depth
open SmallMachineU.EnvelopeLower SmallMachineRank.Heads

namespace Lockstep

variable {q : ℕ} (D : DFA Bool q)

/-- Phase 0 reads both tapes, phase 1 has exhausted the first tape and
phase 2 has exhausted the second. -/
private noncomputable def code : (Fin q × Fin 3) ≃ Fin (q*3) :=
  Fintype.equivFinOfCardEq (by simp)

private def phase (a b : Option Bool) : Fin 3 :=
  if a = none then 1 else if b = none then 2 else 0

private noncomputable def compiled : Reader (q*3) where
  init := code (D.init,0)
  final t := D.final (code.symm t).1
  move s a b w u :=
    ((code.symm s).2 = 1 → a = none) ∧ ((code.symm s).2 = 2 → b = none) ∧
    w = false ∧ u = code (D.step (code.symm s).1 a b,phase a b)

private theorem sound {s t : Fin (q*3)} {x y : List Bool} {v : ℕ}
    (p : Path (compiled D) s x y v t) :
    ((code.symm s).2 = 1 → x = []) ∧ ((code.symm s).2 = 2 → y = []) ∧
    (code.symm t).1 = scan D (code.symm s).1 x y := by
  induction p with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  | @step s u t a b w x y v moves edge _ ih =>
    obtain ⟨first,second,rfl,rfl⟩ := edge
    rw [Equiv.symm_apply_apply] at ih
    obtain ⟨left,right,eq⟩ := ih
    cases a <;> cases b
    · simp at moves
    · have := left rfl
      subst x
      exact ⟨fun _ => rfl,fun h => (by cases second h),eq⟩
    · have := right rfl
      subst y
      refine ⟨fun h => (by cases first h),fun _ => rfl,?_⟩
      cases x <;> exact eq
    · exact ⟨fun h => (by cases first h),fun h => (by cases second h),eq⟩

private theorem complete (s : Fin (q*3)) (x y : List Bool)
    (first : (code.symm s).2 = 1 → x = []) (second : (code.symm s).2 = 2 → y = []) :
    ∃ t, Path (compiled D) s x y 0 t ∧ (code.symm t).1 = scan D (code.symm s).1 x y := by
  match x,y with
  | [], [] => exact ⟨s,.nil _,rfl⟩
  | [], b::ys =>
    let u := code (D.step (code.symm s).1 none (some b),1)
    obtain ⟨t,p,eq⟩ := complete u [] ys (fun _ => rfl) (by simp [u])
    simp only [u,Equiv.symm_apply_apply] at eq
    exact ⟨t,Path.step (D := compiled D) (s := s) (u := u) (a := none) (b := some b) (w := false) (Or.inr (by simp))
      ⟨fun _ => rfl,fun h => (by cases second h),rfl,rfl⟩ p,eq⟩
  | a::xs, [] =>
    let u := code (D.step (code.symm s).1 (some a) none,2)
    obtain ⟨t,p,eq⟩ := complete u xs [] (by simp [u]) (fun _ => rfl)
    simp only [u,Equiv.symm_apply_apply] at eq
    refine ⟨t,Path.step (D := compiled D) (s := s) (u := u) (a := some a) (b := none) (w := false) (Or.inl (by simp))
      ⟨fun h => (by cases first h),fun _ => rfl,rfl,rfl⟩ p,?_⟩
    cases xs <;> exact eq
  | a::xs, b::ys =>
    let u := code (D.step (code.symm s).1 (some a) (some b),0)
    obtain ⟨t,p,eq⟩ := complete u xs ys (by simp [u]) (by simp [u])
    simp only [u,Equiv.symm_apply_apply] at eq
    exact ⟨t,Path.step (D := compiled D) (s := s) (u := u) (a := some a) (b := some b) (w := false) (Or.inl (by simp))
      ⟨fun h => (by cases first h),fun h => (by cases second h),rfl,rfl⟩ p,eq⟩
termination_by x.length + y.length
decreasing_by all_goals simp <;> omega

/-- The independent-head reader uses at most three states per DFA state. -/
theorem presents {R : Rel}
    (spec : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)) :
    ∃ A : Reader (q*3), Tail.Presents A R := by
  refine ⟨compiled D,?_⟩
  intro x y hx hy
  rw [← spec x y hx hy, DFA.Accepts]
  constructor
  · intro accepted
    obtain ⟨t,p,eq⟩ := complete D (code (D.init,0)) (bits x) (bits y)
      (by simp) (by simp)
    rw [Equiv.symm_apply_apply] at eq
    exact ⟨0,t,show D.final (code.symm t).1 by rw [eq]; exact accepted,p⟩
  · rintro ⟨v,t,final,p⟩
    have eq := (sound D p).2.2
    change (code.symm t).1 = scan D (code.symm (code (D.init,0))).1 _ _ at eq
    rw [Equiv.symm_apply_apply] at eq
    exact show D.final (scan D D.init (bits x) (bits y)) by
      rw [← eq]
      exact final

end Lockstep

theorem regular_reader {R : Rel} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) : ∃ r : Rank, r.cmp = R := by
  obtain ⟨q,D,spec⟩ := reg
  exact ⟨⟨q*3,R,Lockstep.presents D spec,wf,tr⟩,rfl⟩

end SmallMachineRank.Depth
