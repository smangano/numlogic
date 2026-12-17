import DepthUnion

/-!
# Costs of combining two-tape readers

Concatenation can enter the second reader on a move from the first
reader's final state. Union uses one additional initial state.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.Heads

abbrev Lang := List Bool → List Bool → Prop

def Cost (q : ℕ) (P : Lang) :=
  ∃ D : Reader q, ∀ x y, P x y ↔ ∃ v, Accepts D x y v

def seqL (P R : Lang) : Lang := fun x y =>
  ∃ a b c d, x = a ++ c ∧ y = b ++ d ∧ P a b ∧ R c d

variable {q r : ℕ} {P R : Lang}

private def swapReader (D : Reader q) : Reader q :=
  {D with move := fun z a b w u => D.move z b a w u}

private theorem swapPath {D : Reader q} {i j : Fin q} {x y : List Bool} {v : ℕ}
    (p : Path D i x y v j) : Path (swapReader D) i y x v j := by
  induction p with
  | nil => exact .nil _
  | step mv edge _ ih => exact .step mv.symm edge ih

theorem Cost.swap (hp : Cost q P) : Cost q (fun x y => P y x) := by
  obtain ⟨D,hd⟩ := hp
  refine ⟨swapReader D,?_⟩
  intro x y
  simp only [hd]
  constructor <;> rintro ⟨v,t,fin,path⟩ <;> exact ⟨v,t,fin,swapPath path⟩

theorem Cost.union (hp : Cost q P) (hr : Cost r R) :
    Cost (1+q+r) (fun x y => P x y ∨ R x y) := by
  obtain ⟨D,hd⟩ := hp
  obtain ⟨E,he⟩ := hr
  obtain ⟨U,hu⟩ := Depth.reader_union D E
  exact ⟨U,fun x y => by simp only [hd,he,hu,exists_or]⟩

namespace Concat

private def first (i : Fin q) : Fin (q+r) := ⟨i.val, by omega⟩
private def second (j : Fin r) : Fin (q+r) := ⟨q+j.val, by omega⟩

/-- A final state in the first copy can also act as the second start. -/
private def entry (D : Reader q) (E : Reader r) (z : Fin (q+r)) (j : Fin r) : Prop :=
  z = second j ∨ ∃ i, z = first i ∧ D.final i ∧ j = E.init

private def concatReader (D : Reader q) (E : Reader r) : Reader (q+r) where
  init := first D.init
  final z := ∃ j, entry D E z j ∧ E.final j
  move z a b w u :=
    (∃ i k, z = first i ∧ D.move i a b w k ∧ u = first k) ∨
    (∃ j k, entry D E z j ∧ E.move j a b w k ∧ u = second k)

private def suffix (D : Reader q) (i : Fin q) : Lang := fun x y =>
  ∃ v t, D.final t ∧ Path D i x y v t

private def remaining (D : Reader q) (E : Reader r) (z : Fin (q+r)) (x y : List Bool) : Prop :=
  (∀ i, z = first i → seqL (suffix D i) (suffix E E.init) x y) ∧
  (∀ j, z = second j → suffix E j x y)

variable {D : Reader q} {E : Reader r} {z t : Fin (q+r)} {x y : List Bool} {v : ℕ}

private theorem at_entry {j : Fin r} (h : entry D E z j) (done : suffix E j x y) :
    remaining D E z x y := by
  rcases h with rfl | ⟨i,rfl,fin,rfl⟩
  · constructor
    · intro i eq
      simp only [first,second,Fin.ext_iff] at eq
      omega
    · intro k eq
      have same : j = k := by simpa [second,Fin.ext_iff] using eq
      exact same ▸ done
  · constructor
    · intro k eq
      have same : i = k := by simpa [first,Fin.ext_iff] using eq
      subst k
      exact ⟨[],[],x,y,rfl,rfl,⟨0,i,fin,.nil i⟩,done⟩
    · intro k eq
      simp only [first,second,Fin.ext_iff] at eq
      omega

private theorem project (p : Path (concatReader D E) z x y v t)
    (fin : (concatReader D E).final t) : remaining D E z x y := by
  induction p with
  | nil =>
    obtain ⟨j,h,f⟩ := fin
    exact at_entry h ⟨0,j,f,.nil j⟩
  | @step s u t a b w x y v mv edge _ ih =>
    rcases edge with ⟨i,k,rfl,e,rfl⟩ | ⟨j,k,h,e,rfl⟩
    · obtain ⟨l,r,c,d,rfl,rfl,⟨_,_,f,path⟩,next⟩ := (ih fin).1 k rfl
      constructor
      · intro j eq
        have same : i = j := by simpa [first,Fin.ext_iff] using eq
        subst j
        exact ⟨a.toList ++ l,b.toList ++ r,c,d,(List.append_assoc ..).symm,
          (List.append_assoc ..).symm,⟨_,_,f,.step mv e path⟩,next⟩
      · intro j eq
        simp only [first,second,Fin.ext_iff] at eq
        omega
    · obtain ⟨_,_,f,path⟩ := (ih fin).2 k rfl
      exact at_entry h ⟨_,_,f,.step mv e path⟩

private theorem lift_second {j k : Fin r} (p : Path E j x y v k)
    (fin : E.final k) (h : entry D E z j) : suffix (concatReader D E) z x y := by
  induction p generalizing z with
  | nil => exact ⟨0,z,⟨_,h,fin⟩,.nil z⟩
  | @step s u t a b w x y v mv edge _ ih =>
    obtain ⟨_,_,f,path⟩ := ih fin (z := second u) (.inl rfl)
    exact ⟨_,_,f,.step mv (.inr ⟨s,u,h,edge,rfl⟩) path⟩

private theorem lift_first {i k : Fin q} {c d : List Bool} (p : Path D i x y v k)
    (fin : D.final k) (tail : suffix E E.init c d) :
    suffix (concatReader D E) (first i) (x ++ c) (y ++ d) := by
  induction p with
  | nil =>
    obtain ⟨_,_,f,path⟩ := tail
    exact lift_second path f (.inr ⟨_,rfl,fin,rfl⟩)
  | @step s u t a b w x y v mv edge _ ih =>
    obtain ⟨_,_,f,path⟩ := ih fin
    rw [List.append_assoc,List.append_assoc]
    exact ⟨_,_,f,.step mv (.inl ⟨s,u,rfl,edge,rfl⟩) path⟩

private theorem concat_ok (D : Reader q) (E : Reader r) (x y : List Bool) :
    seqL (suffix D D.init) (suffix E E.init) x y ↔ ∃ v, Accepts (concatReader D E) x y v := by
  constructor
  · rintro ⟨a,b,c,d,rfl,rfl,⟨_,_,f,path⟩,tail⟩
    exact lift_first path f tail
  · rintro ⟨_,_,fin,p⟩
    exact (project p fin).1 D.init rfl

end Concat

theorem Cost.seq (hp : Cost q P) (hr : Cost r R) : Cost (q+r) (seqL P R) := by
  obtain ⟨D,hd⟩ := hp
  obtain ⟨E,he⟩ := hr
  have h₁ : P = Concat.suffix D D.init := funext fun x => funext fun y => propext (hd x y)
  have h₂ : R = Concat.suffix E E.init := funext fun x => funext fun y => propext (he x y)
  rw [h₁,h₂]
  exact ⟨_,Concat.concat_ok D E⟩

end SmallMachineRank.OrbitMarker
