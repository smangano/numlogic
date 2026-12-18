import SmallMachineRankHeadPattern

/-!
# Mark disjoint copies on the output of an independent-head reader

The extra state is a pending suffix of the pattern. A run may skip a
letter or start marking a copy while idle. Starting pays one point,
and all pending letters must be matched before another copy can start
or the run can finish. A step on the first tape alone leaves this
control unchanged. The rewards of the original reader are forgotten.
-/

namespace SmallMachineRank.Heads

variable {p r t x y : Bin} {q v : Nat}

private def code (i : Fin q) (r : Bin) (hr : r <:+ p) : Fin (q * (p.length+1)) :=
  ⟨i.val * (p.length+1) + r.length, by
    have b := Nat.mul_le_mul_right (p.length+1) i.isLt
    rw [Nat.succ_mul] at b
    have := hr.length_le
    omega⟩

private theorem unique_code {i j : Fin q} {hr : r <:+ p} {ht : t <:+ p}
    (eq : code i r hr = code j t ht) : i = j ∧ r = t := by
  have h := congrArg Fin.val eq
  change i.val * (p.length+1) + r.length = j.val * (p.length+1) + t.length at h
  have len := congrArg (fun n => n % (p.length+1)) h
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr.length_le),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht.length_le)] at len
  constructor
  · apply Fin.ext
    rw [len] at h
    exact Nat.mul_right_cancel (Nat.succ_pos p.length) (Nat.add_right_cancel h)
  · exact (List.suffix_iff_eq_drop.mp hr).trans
      (by rw [len, ← List.suffix_iff_eq_drop.mp ht])

private def Pending (p r y : Bin) (v : Nat) : Prop :=
  ∃ z, y = r ++ z ∧ Packs p z v

private theorem idle : Pending p [] y v ↔ Packs p y v := by
  constructor
  · rintro ⟨z,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

private inductive Mark (p : Bin) : Bin → Option Bool → Bool → Bin → Prop where
  | hold (r : Bin) : Mark p r none false r
  | skip (a) : Mark p [] (some a) false []
  | start {a : Bool} {t : Bin} (eq : p = a :: t) : Mark p [] (some a) true t
  | next (a : Bool) (t : Bin) : Mark p (a :: t) (some a) false t

private theorem unmark {b : Option Bool} {w : Bool}
    (m : Mark p r b w t) (tail : Pending p t y v) :
    Pending p r (b.toList ++ y) (w.toNat + v) := by
  cases m with
  | hold => simpa using tail
  | skip a =>
    apply idle.mpr
    have h := idle.mp tail
    simp only [Bool.toNat_false,Nat.zero_add]
    cases h with
    | zero => exact .zero _
    | more b h =>
      exact Packs.more (a::b) h
  | start e =>
    obtain ⟨z,rfl,h⟩ := tail
    apply idle.mpr
    rw [Bool.toNat_true,Nat.add_comm]
    subst p
    exact .more [] h
  | next a t =>
    obtain ⟨z,rfl,h⟩ := tail
    exact ⟨z,rfl,by simpa using h⟩

private theorem mark (ne : p ≠ []) {b : Option Bool}
    (hr : r <:+ p) (h : Pending p r (b.toList ++ y) v) :
    ∃ t w k, t <:+ p ∧ Mark p r b w t ∧ v = w.toNat + k ∧ Pending p t y k := by
  cases b with
  | none => exact ⟨_,_,_,hr,.hold _,by simp,h⟩
  | some a =>
    change Pending p r (a :: y) v at h
    cases r with
    | cons c r =>
      obtain ⟨z,eq,tail⟩ := h
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨_,_,v,(List.suffix_cons _ _).trans hr,.next _ _,by simp,z,rfl,tail⟩
    | nil =>
      have packs := idle.mp h
      generalize eq : a :: y = word at packs
      cases packs with
      | zero => exact ⟨_,_,0,List.nil_suffix,.skip _,by simp,idle.mpr (.zero _)⟩
      | @more z n gap tail =>
        cases gap with
        | cons c l =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          exact ⟨_,_,n+1,List.nil_suffix,.skip _,by simp,idle.mpr (.more l tail)⟩
        | nil =>
          cases p with
          | nil => contradiction
          | cons c t =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj eq
            exact ⟨_,_,n,List.suffix_cons _ _,.start rfl,by simp [Nat.add_comm],z,rfl,tail⟩

private def marking (D : Reader q) (p : Bin) : Reader (q * (p.length+1)) where
  init := code D.init [] List.nil_suffix
  final f := ∃ i, f = code i [] List.nil_suffix ∧ D.final i
  move f a b w g := ∃ i j r t, ∃ (hr : r <:+ p) (ht : t <:+ p),
    f = code i r hr ∧ g = code j t ht ∧ (∃ old, D.move i a b old j) ∧ Mark p r b w t

variable {D : Reader q} {i j : Fin q}

private theorem lift_mark (ne : p ≠ []) (hr : r <:+ p) {n : Nat}
    (path : Path D i x y n j) (claim : Pending p r y v) :
    Path (marking D p) (code i r hr) x y v (code j [] List.nil_suffix) := by
  induction path generalizing r v with
  | nil i =>
    obtain ⟨z,eq,h⟩ := claim
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    have := packs_length ne h
    have vz : v = 0 := by simpa using this
    subst v
    exact .nil _
  | @step i j k a b old x y n moves edge _ ih =>
    obtain ⟨t,w,m,ht,choose,rfl,tail⟩ := mark ne hr claim
    exact .step moves ⟨i,j,r,t,hr,ht,rfl,rfl,⟨old,edge⟩,choose⟩ (ih ht tail)

private theorem read_mark {f g : Fin (q * (p.length+1))}
    (path : Path (marking D p) f x y v g) (hr : r <:+ p)
    (src : f = code i r hr) (dst : g = code j [] List.nil_suffix) :
    (∃ n, Path D i x y n j) ∧ Pending p r y v := by
  induction path generalizing r i with
  | nil f =>
    obtain ⟨rfl,rfl⟩ := unique_code (src.symm.trans dst)
    exact ⟨⟨_,.nil _⟩,idle.mpr (.zero _)⟩
  | @step f g k a b w x y n moves edge _ ih =>
    obtain ⟨l,m,s,t,hs,ht,fromEq,toEq,⟨old,move⟩,action⟩ := edge
    obtain ⟨rfl,rfl⟩ := unique_code (src.symm.trans fromEq)
    obtain ⟨⟨v,tail⟩,claim⟩ := ih ht toEq dst
    exact ⟨⟨_,.step moves move tail⟩,unmark action claim⟩

/-- A finite product can recognize the same tape pairs and earn exactly
the attainable disjoint-copy counts on the second tape. -/
theorem pattern_product (D : Reader q) (p : Bin) (ne : p ≠ []) :
    ∃ q', ∃ C : Reader q', ∀ x y v,
      Accepts C x y v ↔ (∃ n, Accepts D x y n) ∧ Packs p y v := by
  refine ⟨_,marking D p,?_⟩
  intro x y v
  constructor
  · rintro ⟨f,⟨j,eq,done⟩,path⟩
    obtain ⟨⟨n,h⟩,claim⟩ := read_mark (i := D.init) path List.nil_suffix rfl eq
    exact ⟨⟨n,j,done,h⟩,idle.mp claim⟩
  · rintro ⟨⟨n,j,done,path⟩,h⟩
    exact ⟨_,⟨j,rfl,done⟩,lift_mark ne List.nil_suffix path (idle.mpr h)⟩

end SmallMachineRank.Heads
