import SmallMachineRankHeadPattern

/-!
# Canonical sections for independent heads

On the first move choose between copying the first tape and running the
given comparison. The comparison branch remembers whether the last bit
read on the second tape was one. This excludes the empty word and all
noncanonical names, including when only the first head moves at the end.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower

variable {q : Nat} {D : Reader q}

private abbrev Control (q : Nat) := Fin (2*q + 2)

private def start : Control q := ⟨0,by omega⟩
private def copy : Control q := ⟨1,by omega⟩
private def cmp (s : Fin q) (bit : Bool) : Control q :=
  ⟨2*s.val + bit.toNat + 2,by cases bit <;> simp <;> omega⟩

private def ready (D : Reader q) (z : Control q) (s : Fin q) (bit : Bool) : Prop :=
  (z = start ∧ s = D.init ∧ bit = false) ∨ z = cmp s bit

private def canonicalReader (D : Reader q) : Reader (2*q + 2) where
  init := start
  final z := z = copy ∨ ∃ t, D.final t ∧ z = cmp t true
  move z a b w z' :=
    ((z = start ∨ z = copy) ∧ a = b ∧ z' = copy) ∨
    ∃ s t bit, ready D z s bit ∧ D.move s a b w t ∧ z' = cmp t (b.getD bit)

private theorem cmp_inj {s t : Fin q} {i j : Bool} (h : cmp s i = cmp t j) :
    s = t ∧ i = j := by
  have eq := congrArg Fin.val h
  cases i <;> cases j <;> simp [cmp] at eq <;> simp <;> omega

private theorem last_step (b : Option Bool) (y : Bin) (i : Bool) :
    (b.toList ++ y).getLast?.getD i = y.getLast?.getD (b.getD i) := by
  rw [List.getLast?_append]
  cases y.getLast? <;> cases b <;> rfl

private def spec (D : Reader q) (z : Control q) (x y : Bin) : Prop :=
  ((z = start ∨ z = copy) ∧ x = y) ∨
  ∃ s i t v, ready D z s i ∧ D.final t ∧ Path D s x y v t ∧ y.getLast?.getD i = true

private theorem sound {z z' : Control q} {x y : Bin} {v : Nat}
    (path : Path (canonicalReader D) z x y v z') (done : (canonicalReader D).final z') :
    spec D z x y := by
  induction path with
  | nil z =>
    rcases done with h | ⟨s,f,h⟩
    · exact .inl ⟨.inr h,rfl⟩
    · exact .inr ⟨s,true,s,0,.inr h,f,.nil _,rfl⟩
  | @step z u t a b w x y v moves edge tail ih =>
    rcases edge with ⟨mode,rfl,rfl⟩ | ⟨s,t',bit,mode,edge,rfl⟩
    · rcases ih done with ⟨_,rfl⟩ | ⟨_,_,_,_,h,_⟩
      · exact .inl ⟨mode,rfl⟩
      · simp [ready,start,copy,cmp,Fin.ext_iff] at h
    · rcases ih done with ⟨h,_⟩ | ⟨s',i,r,k,h,f,p,last⟩
      · simp [start,copy,cmp,Fin.ext_iff] at h
      rcases h with ⟨h,_⟩ | h
      · simp [start,cmp,Fin.ext_iff] at h
      obtain ⟨rfl,rfl⟩ := cmp_inj h
      exact .inr ⟨s,bit,r,_,mode,f,.step moves edge p,by rw [last_step,last]⟩

private theorem compare_path {s t : Fin q} {x y : Bin} {v : Nat} {i : Bool} {z : Control q}
    (path : Path D s x y v t) (mode : ready D z s i) (last : y.getLast?.getD i = true) :
    Path (canonicalReader D) z x y v (cmp t true) := by
  induction path generalizing i z with
  | nil s =>
    change i = true at last
    subst i
    rcases mode with ⟨_,_,h⟩ | rfl
    · contradiction
    · exact .nil _
  | @step s u t a b w x y v moves edge tail ih =>
    rw [last_step] at last
    exact .step moves (.inr ⟨s,u,i,mode,edge,rfl⟩) (ih (.inr rfl) last)

private theorem copy_path (D : Reader q) (x : Bin) {z : Control q}
    (mode : z = start ∨ z = copy) (nonempty : z = start → x ≠ []) :
    Path (canonicalReader D) z x x 0 copy := by
  induction x generalizing z with
  | nil =>
    rcases mode with h | rfl
    · exact False.elim (nonempty h rfl)
    · exact .nil _
  | cons b x ih =>
    exact Path.step (D := canonicalReader D) (s := z) (u := copy)
      (a := some b) (b := some b) (w := false)
      (.inl (by simp)) (.inl ⟨mode,rfl,rfl⟩)
      (ih (.inr rfl) (by simp [copy,start,Fin.ext_iff]))

/-- Canonical restriction on the second tape and addition of the diagonal
preserve one-way rational recognition, using only 2q + 2 states. -/
theorem canonical {R : Rel} (h : Rational R) : ∃ q, ∃ D : Reader q, Presents D R := by
  obtain ⟨q,D,recognizes⟩ := h
  refine ⟨_,canonicalReader D,?_⟩
  intro x hx y
  constructor
  · rintro ⟨_,_,done,path⟩
    rcases sound path done with ⟨_,eq⟩ | ⟨s,i,t,v,mode,f,p,last⟩
    · exact ⟨x,hx,.inl rfl,eq⟩
    rcases mode with ⟨_,rfl,rfl⟩ | bad
    · have endBit : y.getLast? = some true := by
        cases e : y.getLast? with
        | none => rw [e] at last; contradiction
        | some b => rw [e] at last; exact congrArg some last
      obtain ⟨z,hz,eq⟩ := of_bits y endBit
      exact ⟨z,hz,.inr ((recognizes x z hx hz).mpr ⟨v,t,f,by rw [eq]; exact p⟩),eq⟩
    · change start = cmp s i at bad
      simp [start,cmp,Fin.ext_iff] at bad
  · rintro ⟨z,hz,rel,rfl⟩
    rcases rel with rfl | rel
    · exact ⟨0,copy,.inl rfl,copy_path D _ (.inl rfl) (fun _ e => by
        have last := bits_last hz
        rw [e] at last
        contradiction)⟩
    obtain ⟨v,t,done,path⟩ := (recognizes x z hx hz).mp rel
    exact ⟨v,cmp t true,.inr ⟨t,done,rfl⟩,
      compare_path path (.inl ⟨rfl,rfl,rfl⟩) (by rw [bits_last hz]; rfl)⟩

end SmallMachineRank.Heads
