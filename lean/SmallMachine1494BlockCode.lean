import SmallMachine1494Separation

/-!
# Finite-window conjugacies of one-sided orbit closures

A point belongs to the orbit closure of u precisely when each of its
finite blocks occurs in u (Included). A code reads the current symbol
and a bounded number of symbols to the right. Its action outside the
specified orbit closure need not be invertible.
-/

namespace SmallMachine1494BlockCode
open SmallMachine1494Stream SmallMachine1494Separation SmallMachine1494Recurrent

def shift (u : Sequence) : Sequence := fun a => u (a+1)

structure Code where
  run : Sequence → Sequence
  delay : Nat
  agree : ∀ {u v : Sequence} {a b : Nat}, Match u v a b (delay+1) →
    run u a = run v b

variable {u v w z : Sequence}

theorem contains (u : Sequence) : Included u u :=
  fun a _ => ⟨a,fun _ _ => rfl⟩

theorem shift_in (u : Sequence) : Included (shift u) u :=
  fun a _ => ⟨a+1,fun m _ => by unfold shift; rw [show a+m+1 = a+1+m by omega]⟩

theorem return_shift (h : Recurrent u) : Included u (shift u) := by
  intro a n
  obtain ⟨k,le,e⟩ := h (a+n) 1
  refine ⟨k+a-1,fun m lt => ?_⟩
  unfold shift
  rw [show k+a-1+m+1 = k+(a+m) by omega]
  exact (e _ (by omega)).symm

namespace Code

/-- Sliding the window is the same as shifting the result. -/
theorem commutes (f : Code) (u : Sequence) : f.run (shift u) = shift (f.run u) := by
  funext a
  apply f.agree (b := a+1)
  intro m _
  unfold shift
  rw [show a+m+1 = a+1+m by omega]

/-- An explicit uniform modulus of continuity in the prefix metric. -/
theorem transfer (f : Code) {a b n : Nat} (e : Match u v a b (n+f.delay)) :
    Match (f.run u) (f.run v) a b n := by
  intro m hm
  apply f.agree
  intro k hk
  rw [Nat.add_assoc,Nat.add_assoc]
  exact e _ (by omega)

theorem maps (f : Code) (h : Included u v) : Included (f.run u) (f.run v) := by
  intro a n
  obtain ⟨b,e⟩ := h a (n+f.delay)
  exact ⟨b,f.transfer e⟩

theorem returns (f : Code) (h : Recurrent u) : Recurrent (f.run u) := by
  intro n t
  obtain ⟨k,le,e⟩ := h (n+f.delay) t
  have m : Match u u k 0 (n+f.delay) := fun i hi => by simpa using e i hi
  exact ⟨k,le,fun i hi => by simpa using f.transfer m i hi⟩

def ident : Code where
  run := id
  delay := 0
  agree e := e 0 (by decide)

def comp (g f : Code) : Code where
  run z := g.run (f.run z)
  delay := g.delay + f.delay
  agree e := by
    apply g.agree
    apply f.transfer
    rw [show g.delay+1+f.delay = g.delay+f.delay+1 by omega]
    exact e

/-- Equality on the generating point implies equality on its orbit closure. -/
theorem extend {f g : Code} (e : f.run u = g.run u) (h : Included z u) :
    f.run z = g.run z := by
  funext a
  obtain ⟨b,eq⟩ := h a (f.delay+g.delay+1)
  exact (f.agree (a := a) (b := b) (u := z) (v := u) fun m hm => eq m (by omega)).trans
    ((congrFun e b).trans
      (g.agree (a := a) (b := b) (u := z) (v := u) fun m hm => eq m (by omega)).symm)

end Code

/-- A pair of codes that are inverse on the two specified orbit closures. -/
structure Between (u v : Sequence) (f g : Code) : Prop where
  forward : ∀ z, Included z u → Included (f.run z) v ∧ g.run (f.run z) = z
  backward : ∀ z, Included z v → Included (g.run z) u ∧ f.run (g.run z) = z

def Conjugate (u v : Sequence) : Prop := ∃ f g, Between u v f g

theorem on_generators {f g : Code} (a : f.run u = v) (b : g.run v = u) :
    Between u v f g where
  forward _ h := ⟨a ▸ f.maps h,Code.extend (f := g.comp f) (g := .ident)
    (show g.run (f.run u) = u by rw [a,b]) h⟩
  backward _ h := ⟨b ▸ g.maps h,Code.extend (f := f.comp g) (g := .ident)
    (show f.run (g.run v) = v by rw [b,a]) h⟩

theorem Between.change {f g : Code} (h : Between u v f g)
    (vw : Included v w) (wv : Included w v) : Between u w f g where
  forward z a := ⟨(h.forward z a).1.trans vw,(h.forward z a).2⟩
  backward z a := h.backward z (a.trans wv)

theorem Conjugate.refl (u : Sequence) : Conjugate u u :=
  ⟨.ident,.ident,on_generators rfl rfl⟩

theorem Conjugate.symm (h : Conjugate u v) : Conjugate v u := by
  obtain ⟨f,g,h⟩ := h
  exact ⟨g,f,h.backward,h.forward⟩

theorem Conjugate.trans (a : Conjugate u v) (b : Conjugate v w) :
    Conjugate u w := by
  obtain ⟨f,g,h⟩ := a
  obtain ⟨l,r,k⟩ := b
  refine ⟨l.comp f,g.comp r,?_,?_⟩
  · intro t ht
    obtain ⟨e,p⟩ := h.forward t ht
    obtain ⟨d,q⟩ := k.forward _ e
    exact ⟨d, (congrArg g.run q).trans p⟩
  · intro t ht
    obtain ⟨e,p⟩ := k.backward t ht
    obtain ⟨d,q⟩ := h.backward _ e
    exact ⟨d, (congrArg l.run q).trans p⟩

end SmallMachine1494BlockCode
