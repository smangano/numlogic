import SmallMachineReturnWord

/-!
# Any trap contains a state admitting returns with both first moves

We only need the finite bound on the orbit, not a search through the
graph. Remove a vertex whenever a path leads to a region missing it.
-/
namespace SmallMachineTwoLoops
open SmallMachineSingle SmallMachineReturnWord

variable {k x : Nat} {u v : List Bool}

theorem target_append (k x : Nat) (u v : List Bool) :
    target k (u++v) x = target k v (target k u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih (move k b x)

theorem forward (hk : 5≤k) (a : Avoids k x) (u : List Bool) :
    Avoids k (target k u x) := by
  refine ⟨remains hk a.1 (a.2 u), fun v => ?_⟩
  have p := a.2 (u++v)
  rw [SmallMachineReturnWord.append,Bool.and_eq_true] at p
  exact p.2

/-- Every extension has a return path to this state. -/
def Recurrent (k x : Nat) := ∀ u, ∃ v, target k v (target k u x) = x

theorem finite (xs : List Nat) (h : ∀ u, target k u x ∈ xs) :
    ∃ p, Recurrent k (target k p x) := by
  induction xs generalizing x with
  | nil => simp at h
  | cons y ys ih =>
    by_cases r : ∃ u, target k u x = y
    · obtain ⟨u, hu⟩ := r
      by_cases c : Recurrent k y
      · exact ⟨u, hu.symm ▸ c⟩
      have miss : ∃ v, ¬ ∃ w, target k w (target k v y) = y := by
        apply Classical.byContradiction
        intro b
        exact c (fun v => Classical.byContradiction fun f => b ⟨v,f⟩)
      obtain ⟨v,hv⟩ := miss
      have t (w : List Bool) : target k w (target k v y) ∈ ys := by
        have g := h (u++v++w)
        rw [target_append,target_append,hu,List.mem_cons] at g
        exact g.resolve_left fun e => hv ⟨w,e⟩
      obtain ⟨w,hw⟩ := ih t
      exact ⟨u++v++w,by rw [target_append,target_append,hu]; exact hw⟩
    · exact ih fun u => (List.mem_cons.mp (h u)).resolve_left fun e => r ⟨u,e⟩

theorem recurrent (hk : 5≤k) (a : Avoids k x) :
    ∃ p, Avoids k (target k p x) ∧ Recurrent k (target k p x) := by
  obtain ⟨p,hp⟩ := finite (k:=k) (x:=x) (List.range (2^k))
    (fun u => List.mem_range.mpr (forward hk a u).1.1)
  exact ⟨p, forward hk a p, hp⟩

/-- Both loops, including their final tests, pass. -/
def Fork (k x : Nat) := Small k x ∧ ∀ b : Bool, ∃ w,
    target k (b::w) x = x ∧ passes k (b::w) x = true

theorem fork (hk : 5≤k) (a : Avoids k x) :
    ∃ p, Avoids k (target k p x) ∧ Fork k (target k p x) := by
  obtain ⟨p,f,h⟩ := recurrent hk a
  refine ⟨p,f,f.1,fun b => ?_⟩
  obtain ⟨w,r⟩ := h [b]
  exact ⟨w,r,f.2 _⟩

theorem sufficient (hk : 5≤k) (h : ∀ x, ¬Fork k x) :
    ∃ w, Clear k w := by
  apply simultaneous hk
  intro x l
  apply Classical.byContradiction
  intro f
  have a : Avoids k x := by
    refine ⟨l, fun u => ?_⟩
    cases p : passes k u x
    · exact False.elim (f ⟨u,p⟩)
    · rfl
  obtain ⟨p,_,g⟩ := fork hk a
  exact h _ g

end SmallMachineTwoLoops
