import DepthCore

/-!
# Union of two readers

The extra initial state can take the first move of either reader.
All destinations lie in disjoint copies of their original state sets,
so the choice persists until the end of the run.
-/

namespace SmallMachineRank.Depth
open SmallMachineRank.Heads

variable {q r n : ℕ} {x y : List Bool} {v : ℕ}

private abbrev State (q r : ℕ) := Fin (1+q+r)

private def left (i : Fin q) : State q r := ⟨1+i.val, by omega⟩
private def right (i : Fin r) : State q r := ⟨1+q+i.val, by omega⟩

private def ready (D : Reader q) (f : Fin q → Fin n) (z : Fin n) (i : Fin q) : Prop :=
  (z.val = 0 ∧ i = D.init) ∨ z = f i

private def combine (D : Reader q) (E : Reader r) : Reader (1+q+r) where
  init := ⟨0, by omega⟩
  final z := (∃ i, ready D left z i ∧ D.final i) ∨ (∃ i, ready E right z i ∧ E.final i)
  move z a b w u :=
    (∃ i j, ready D left z i ∧ D.move i a b w j ∧ u = left j) ∨
    (∃ i j, ready E right z i ∧ E.move i a b w j ∧ u = right j)

private def branch (D : Reader q) (f : Fin q → Fin n) (z : Fin n)
    (x y : List Bool) (v : ℕ) : Prop :=
  ∃ i t, ready D f z i ∧ D.final t ∧ Path D i x y v t

private theorem project {D : Reader q} {E : Reader r} {z t : State q r}
    (p : Path (combine D E) z x y v t) (ok : (combine D E).final t) :
    branch D left z x y v ∨ branch E right z x y v := by
  induction p with
  | nil =>
    rcases ok with ⟨i,h,fin⟩ | ⟨i,h,fin⟩
    · exact .inl ⟨i,i,h,fin,.nil i⟩
    · exact .inr ⟨i,i,h,fin,.nil i⟩
  | step mv edge _ ih =>
    rcases edge with ⟨i,j,h,e,rfl⟩ | ⟨i,j,h,e,rfl⟩ <;>
      rcases ih ok with ⟨k,t,at_k,fin,p⟩ | ⟨k,t,at_k,fin,p⟩ <;>
      simp [ready,left,right,Fin.ext_iff] at at_k
    · have : j = k := by omega
      subst k
      exact .inl ⟨i,t,h,fin,.step mv e p⟩
    · omega
    · omega
    · have : j = k := by omega
      subst k
      exact .inr ⟨i,t,h,fin,.step mv e p⟩

private theorem lift {D : Reader q} {U : Reader n} (f : Fin q → Fin n)
    (start : U.init.val = 0)
    (done : ∀ z i, ready D f z i → D.final i → U.final z)
    (step : ∀ z i a b w j, ready D f z i → D.move i a b w j → U.move z a b w (f j))
    (h : Accepts D x y v) : Accepts U x y v := by
  obtain ⟨t,fin,p⟩ := h
  suffices ∀ z i, ready D f z i → Path D i x y v t →
      ∃ u, U.final u ∧ Path U z x y v u from this _ _ (.inl ⟨start,rfl⟩) p
  intro z i at_i path
  clear p
  induction path generalizing z with
  | nil => exact ⟨z,done _ _ at_i fin,.nil z⟩
  | step mv edge _ ih =>
    obtain ⟨u,ok,tail⟩ := ih fin _ (.inr rfl)
    exact ⟨u,ok,.step mv (step _ _ _ _ _ _ at_i edge) tail⟩

private theorem accepts (D : Reader q) (E : Reader r) :
    Accepts (combine D E) x y v ↔ Accepts D x y v ∨ Accepts E x y v := by
  constructor
  · rintro ⟨t,ok,p⟩
    rcases project p ok with ⟨i,u,h,fin,path⟩ | ⟨i,u,h,fin,path⟩ <;>
      simp only [ready,combine,left,right,Fin.ext_iff] at h
    · have : i = D.init := by omega
      exact .inl ⟨u,fin,this ▸ path⟩
    · have : i = E.init := by omega
      exact .inr ⟨u,fin,this ▸ path⟩
  · rintro (h | h)
    · exact lift left rfl (fun _ i a b => .inl ⟨i,a,b⟩)
        (fun _ i _ _ _ j a b => .inl ⟨i,j,a,b,rfl⟩) h
    · exact lift right rfl (fun _ i a b => .inr ⟨i,a,b⟩)
        (fun _ i _ _ _ j a b => .inr ⟨i,j,a,b,rfl⟩) h

/-- The union construction also works on noncanonical or empty tapes. -/
theorem reader_union (D : Reader q) (E : Reader r) :
    ∃ U : Reader (1+q+r), ∀ x y v,
      Accepts U x y v ↔ Accepts D x y v ∨ Accepts E x y v :=
  ⟨combine D E, fun _ _ _ => accepts D E⟩

/-- A union that is itself transitive and well-founded costs one extra
state beyond the sum of the two state budgets. -/
theorem makes_union {R S : Rel} (one : Makes q R) (two : Makes r S)
    (tr : Trans (fun x y => R x y ∨ S x y))
    (wf : WellFounded (Edge (fun x y => R x y ∨ S x y))) :
    Makes (1+q+r) (fun x y => R x y ∨ S x y) := by
  obtain ⟨D,hd⟩ := one.1
  obtain ⟨E,he⟩ := two.1
  refine ⟨⟨combine D E, ?_⟩,wf,tr⟩
  intro x y hx hy
  simp only [hd x y hx hy, he x y hx hy, accepts, exists_or]

end SmallMachineRank.Depth
