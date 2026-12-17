import TailArithmetic
import TailCut
import TailPeriod
import TailPump

/-!
# Uniform obstruction for transitive rational rankings

All words below are read from low bits to high bits. The arbitrary common
part can be much longer than either of the two runs of high ones.
-/

namespace SmallMachineRank.Tail
open SmallMachineU.EnvelopeLower SmallMachineRank.Heads

/-- Truth on positive integers is the only constraint on the reader. -/
def Presents {q : ℕ} (D : Reader q) (R : Rel) : Prop :=
  ∀ x y, 0 < x → 0 < y → (R x y ↔ ∃ v, Accepts D (bits x) (bits y) v)

private abbrev word (p : List Bool) (a i : ℕ) := p ++ List.replicate (a+i) true

private theorem extend {q : ℕ} {D : Reader q} {p : List Bool} {a i j e : ℕ}
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (large : q * (p.length+a+1) + q*i ≤ j)
    (yes : ∃ v, Accepts D (word p a i) (word p a j) v) (k : ℕ) :
    ∃ v, Accepts D (word p a i) (word p a (j+k*e)) v := by
  obtain ⟨v,t,done,run⟩ := yes
  obtain ⟨s,l,r,m,n,eq,_,left,right⟩ := split_output run
    (y₁ := p) (y₂ := List.replicate (a+j) true) rfl
  have len := congrArg List.length eq
  simp only [word, List.length_append, List.length_replicate] at len
  have len' : q * (r.length+1) ≤ a+j := by
    have bound := Nat.mul_le_mul_left q (show r.length+1 ≤ p.length+a+1+i by omega)
    rw [Nat.mul_add q (p.length+a+1)] at bound
    omega
  obtain ⟨v',more⟩ := stretch D aligned s t r _ _ len' right k
  refine ⟨m+v',t,done,?_⟩
  have full := Heads.append left more
  rw [← eq, Nat.add_assoc a j] at full
  exact full

private theorem pump_at_cut {q : ℕ} {D : Reader q} {p l r : List Bool}
    {a e i j m n : ℕ} {s t : Fin q}
    (left : Path D D.init l r m s) (right : Path D s (List.replicate i true)
      (List.replicate j true) n t) (done : D.final t)
    (hx : p ++ List.replicate a true = l ++ List.replicate i true)
    (hy : p ++ List.replicate (a+e) true = r ++ List.replicate j true) (big : q ≤ i) :
    ∃ u w : ℕ, 0 < u ∧ u ≤ q ∧ ∀ k : ℕ, ∃ v,
      Accepts D (word p a (u*k)) (word p a (e+w*k)) v := by
  obtain ⟨u,w,hu,uq,pump⟩ := ray right big
  refine ⟨u,w,hu,uq,?_⟩
  intro k
  obtain ⟨v',path⟩ := pump k
  have full := Heads.append left path
  rw [List.replicate_add, List.replicate_add, ← List.append_assoc,
    ← List.append_assoc, ← hx, ← hy] at full
  refine ⟨m+v',t,done,?_⟩
  simp only [word, List.replicate_add, List.append_assoc] at full ⊢
  exact full

/-- At any cut of an accepting path where only ones remain on both tapes,
fewer than q ones can remain on the first tape. This is the linear part
of the obstruction and needs no bound on the length of the common prefix. -/
theorem few_ones_left {q a e i j m n : ℕ} {R : Rel} {p l r : List Bool}
    {D : Reader q} {s t : Fin q} (ok : Presents D R) (wf : WellFounded (Edge R))
    (tr : Trans R) (ha : q ≤ a) (he : 0 < e)
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (left : Path D D.init l r m s) (right : Path D s (List.replicate i true)
      (List.replicate j true) n t) (done : D.final t)
    (X : p ++ List.replicate a true = l ++ List.replicate i true)
    (Y : p ++ List.replicate (a+e) true = r ++ List.replicate j true) : i < q := by
  have hq : 0 < q := Nat.zero_lt_of_lt D.init.isLt
  by_contra! big
  obtain ⟨u,w,hu,uq,pump⟩ := pump_at_cut left right done X Y big
  have words (d : ℕ) : ∃ z, 0 < z ∧ bits z = word p a d := by
    apply of_bits
    unfold word
    rw [List.getLast?_append, List.getLast?_replicate, ite_eq_right (by omega)]
    rfl
  choose z pos spell using words
  let S (i j : ℕ) := R (z i) (z j)
  have iffS (i j : ℕ) : S i j ↔ ∃ v, Accepts D (word p a i) (word p a j) v := by
    rw [show S i j = R (z i) (z j) from rfl, ok _ _ (pos i) (pos j), spell, spell]
  have well : WellFounded (fun j i => S i j) :=
    Subrelation.wf (fun {j i} r => show Edge R (z j) (z i) from ⟨pos _,pos _,r⟩)
      (InvImage.wf z wf)
  have trans (i j k : ℕ) := tr (z i) (z j) (z k) (pos i) (pos j) (pos k)
  apply no_ray S trans well q (q * (p.length+a+1)) e
    hq (Nat.mul_pos hq (by omega)) he aligned
    _ e he (dvd_refl e) u w hu uq
  · exact fun k => (iffS _ _).mpr (pump k)
  · intro i j large hij k
    exact (iffS _ _).mpr (extend aligned large ((iffS _ _).mp hij) k)

/-- For two all-ones inputs one can cut at the start, even if the reader
has unbounded lag. A linear threshold therefore suffices. -/
theorem rejects_unary {q a e x y : ℕ} {R : Rel}
    (D : Reader q) (ok : Presents D R) (wf : WellFounded (Edge R)) (tr : Trans R)
    (ha : q ≤ a) (he : 0 < e) (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (hx : 0 < x) (hy : 0 < y)
    (bx : bits x = List.replicate a true)
    (by' : bits y = List.replicate (a+e) true) : ¬ R x y := by
  intro rel
  obtain ⟨v,t,done,run⟩ := (ok x y hx hy).mp rel
  rw [bx,by'] at run
  exact ha.not_gt (few_ones_left (p := []) ok wf tr ha he aligned
    (.nil D.init) run done rfl rfl)

/-- Once the common high run is sufficiently long, no comparison can accept
an aligned extension, independently of the remaining bits of the input. -/
theorem rejects_quadratic {q a e x y : ℕ} {R : Rel} {p : List Bool}
    (D : Reader q) (ok : Presents D R) (wf : WellFounded (Edge R)) (tr : Trans R)
    (long : 2*q^2 ≤ a) (he : 0 < e)
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (hx : 0 < x) (hy : 0 < y)
    (bx : bits x = p ++ List.replicate a true)
    (by' : bits y = p ++ List.replicate (a+e) true) : ¬ R x y := by
  intro rel
  have hq : 0 < q := Nat.zero_lt_of_lt D.init.isLt
  have ha : q ≤ a := by
    have h := Nat.pow_le_pow_right hq (by decide : 1 ≤ 2)
    rw [pow_one] at h
    omega
  obtain ⟨v,t,done,run⟩ := (ok x y hx hy).mp rel
  rw [bx,by'] at run
  obtain ⟨l,r,s,i,j,m,n,X,Y,full,left,right⟩ := cut run
  have small := few_ones_left ok wf tr ha he aligned left right done X Y
  have eq : j = a+e := by omega
  subst j
  have rp : r = p := List.append_cancel_right Y.symm
  subst r
  obtain ⟨_,short⟩ := quadratic_period D a e i long aligned (by omega) s t n right
  have loop : R x x := by
    rw [ok x x hx hx,bx]
    have path := Heads.append left short
    rw [← X] at path
    exact ⟨_,t,done,path⟩
  have irrefl : ∀ z, ¬ Edge R z z := by
    intro z
    induction z using wf.induction with
    | h z ih => exact fun hz => ih z hz hz
  exact irrefl x ⟨hx,hx,loop⟩

/-- Compatibility with the original cubic threshold. -/
theorem rejects {q a e x y : ℕ} {R : Rel} {p : List Bool}
    (D : Reader q) (ok : Presents D R) (wf : WellFounded (Edge R)) (tr : Trans R)
    (long : q^2 + q^3 ≤ a) (he : 0 < e)
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (hx : 0 < x) (hy : 0 < y)
    (bx : bits x = p ++ List.replicate a true)
    (by' : bits y = p ++ List.replicate (a+e) true) : ¬ R x y := by
  have := Nat.pow_le_pow_right (Nat.zero_lt_of_lt D.init.isLt) (by decide : 2 ≤ 3)
  exact rejects_quadratic D ok wf tr (by omega) he aligned hx hy bx by'

end SmallMachineRank.Tail
