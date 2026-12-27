import SmallMachine1494Free

/-!
# Finite reachability versus one escaping control sequence

This is the finitely branching ray argument (König's infinity lemma)
specialized to directed paths of 1494 with one free bit. At each choice
we delete the current vertex, keeping a successor from which arbitrarily
large vertices are still reachable. Merely finding an infinite path would
allow a loop. The deletion ensures that the constructed path is simple.
-/

namespace SmallMachine1494FreeRay
open SmallMachineSlow SmallMachine1494Exchange SmallMachine1494Free

/-- A single infinite sequence of low bits, chosen before the ticks. -/
def EscapingControl : Prop :=
  ∃ (u : Nat → Bit) (x : Nat → Nat), x 0 = 2 ∧
    (∀ i, x (i+1) = tick 1494 (2*(x i/2) + (u i).val)) ∧
    ∀ b : Nat, ∃ t, ∀ i, t ≤ i → b < x i

private inductive Walk (P : Nat → Prop) : Nat → Nat → Prop where
  | done {x} : P x → Walk P x x
  | cons {x y z} : P x → Step x y → Walk P y z → Walk P x z

private theorem Walk.snoc {x y z : Nat} (p : Walk (fun _ => True) x y)
    (e : Step y z) : Walk (fun _ => True) x z := by
  induction p with
  | done => exact .cons trivial e (.done trivial)
  | cons _ first _ ih => exact .cons trivial first (ih e)

private theorem projected {y : Nat} (p : Reach 1 0 1 2 y) :
    Walk (fun _ => True) 1 (y/2) := by
  induction p with
  | refl => exact .done trivial
  | @tick y _ ih => exact ih.snoc (project_tick y 1)
  | @swap h _ ih =>
    rwa [show (1+2^1*h)/2 = (0+2^1*h)/2 by omega]
  | @swapBack h _ ih =>
    rwa [show (0+2^1*h)/2 = (1+2^1*h)/2 by omega]

private def remove (P : Nat → Prop) (x : Nat) := fun z => P z ∧ z ≠ x

/-- Either the walk avoids x or there is a tail after its last visit. -/
private theorem last_exit {P : Nat → Prop} {x y z : Nat}
    (p : Walk P y z) (ne : z ≠ x) :
    Walk (remove P x) y z ∨ ∃ v, Step x v ∧ Walk (remove P x) v z := by
  induction p with
  | done h => exact .inl (.done ⟨h,ne⟩)
  | @cons u v w hu e _ ih =>
    rcases ih ne with tail | found
    · by_cases eq : u = x
      · exact .inr ⟨v,eq ▸ e,tail⟩
      · exact .inl (.cons ⟨hu,eq⟩ e tail)
    · exact .inr found

private def Large (P : Nat → Prop) (x : Nat) :=
  ∀ m : Nat, ∃ z, Walk P x z ∧ m < z

private theorem allowed {P : Nat → Prop} {x : Nat} (h : Large P x) : P x := by
  obtain ⟨_,p,_⟩ := h 0
  cases p with
  | done h => exact h
  | cons h _ _ => exact h

private theorem extend {P : Nat → Prop} {x : Nat} (h : Large P x) :
    ∃ v, Step x v ∧ Large (remove P x) v := by
  by_cases h0 : Large (remove P x) (g 0 x)
  · exact ⟨_,.inl rfl,h0⟩
  by_cases h1 : Large (remove P x) (g 1 x)
  · exact ⟨_,.inr rfl,h1⟩
  obtain ⟨m,hm⟩ := Classical.not_forall.mp h0
  obtain ⟨n,hn⟩ := Classical.not_forall.mp h1
  obtain ⟨z,p,big⟩ := h (x+m+n)
  rcases last_exit p (by omega : z ≠ x) with never | ⟨v,e,tail⟩
  · cases never with
    | done h => exact (h.2 rfl).elim
    | cons h _ _ => exact (h.2 rfl).elim
  · rcases e with rfl | rfl
    · exact (hm ⟨z,tail,by omega⟩).elim
    · exact (hn ⟨z,tail,by omega⟩).elim

private structure Node where
  P : Nat → Prop
  x : Nat
  h : Large P x

private noncomputable def child (p : Node) : Node :=
  ⟨remove p.P p.x, Classical.choose (extend p.h), (Classical.choose_spec (extend p.h)).2⟩

private noncomputable def path (r : Node) : Nat → Node
  | 0 => r
  | i+1 => child (path r i)

private theorem simple (r : Node) {i j : Nat} (lt : i < j) :
    (path r j).x ≠ (path r i).x := by
  have h : ∀ k, i < k → ∀ v, (path r k).P v → v ≠ (path r i).x := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro l v hv
      change (path r k).P v ∧ v ≠ (path r k).x at hv
      by_cases eq : i = k
      · exact eq.symm ▸ hv.2
      · exact ih (by omega) v hv.1
  exact h j lt _ (allowed (path r j).h)

private theorem leaves (r : Node) (b : Nat) :
    ∃ t, ∀ i, t ≤ i → b < (path r i).x := by
  have avoids (n : Nat) : ∃ t, ∀ i, t ≤ i → (path r i).x ≠ n := by
    by_cases hit : ∃ t, (path r t).x = n
    · obtain ⟨t,rfl⟩ := hit
      exact ⟨t+1,fun i hi => simple r hi⟩
    · exact ⟨0,fun i _ eq => hit ⟨i,eq⟩⟩
  induction b with
  | zero =>
    obtain ⟨t,h⟩ := avoids 0
    exact ⟨t,fun i hi => Nat.pos_of_ne_zero (h i hi)⟩
  | succ b ih =>
    obtain ⟨s,hs⟩ := avoids (b+1)
    obtain ⟨t,ht⟩ := ih
    exact ⟨max s t,fun i hi => by
      have := hs i (by omega)
      have := ht i (by omega)
      omega⟩

theorem escaping_iff : EscapingControl ↔ Unbounded := by
  constructor
  · rintro ⟨u,x,h0,hx,esc⟩ c
    have reaches (i : Nat) : Reach 1 0 1 2 (x i) := by
      induction i with
      | zero => rw [h0]; exact .refl
      | succ i ih =>
        rw [hx]
        exact (ih.choose (z := 2*(x i/2) + (u i).val) (by omega)).tick
    obtain ⟨t,ht⟩ := esc (2^c)
    exact ⟨_,reaches t,Nat.le_of_lt (ht t (Nat.le_refl _))⟩
  · intro h
    have large : Large (fun _ => True) 1 := by
      intro m
      obtain ⟨z,p,big⟩ := h (m+1)
      rw [Nat.pow_succ] at big
      have : m < 2^m := Nat.lt_two_pow_self
      exact ⟨_,projected p,by omega⟩
    let r : Node := ⟨_,1,large⟩
    let y := fun i => (path r i).x
    have select (i : Nat) : ∃ b : Bit,
        tick 1494 (2*y i + b.val) / 2 = y (i+1) := by
      have p : Step (y i) (y (i+1)) := (Classical.choose_spec (extend (path r i).h)).1
      rcases p with e | e
      · exact ⟨0,(choose_tick _ _).trans e.symm⟩
      · exact ⟨1,(choose_tick _ _).trans e.symm⟩
    let u := fun i => Classical.choose (select i)
    let x : Nat → Nat := fun i => match i with
      | 0 => 2
      | j+1 => tick 1494 (2*y j + (u j).val)
    have high (i : Nat) : x i / 2 = y i := by
      cases i with
      | zero => simp [x, y, path, r]
      | succ j => exact Classical.choose_spec (select j)
    refine ⟨u,x,rfl,fun i => ?_,fun b => ?_⟩
    · rw [high]
    · obtain ⟨t,ht⟩ := leaves r b
      refine ⟨t,fun i hi => ?_⟩
      have : b < y i := ht i hi
      rw [← high] at this
      omega

end SmallMachine1494FreeRay
