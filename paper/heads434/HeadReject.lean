import TailReject

/-!
# An aligned run of ones at the low end

Read from the low bits first. Both tapes have an initial run of ones
followed by the same arbitrary suffix. Cutting just after the second
run gives a quadratic threshold independent of the suffix length.
-/

namespace SmallMachineRank.Tail
open SmallMachineU.EnvelopeLower SmallMachineRank.Heads

private abbrev headWord (T : List Bool) (a i : ℕ) := List.replicate (a+i) true ++ T

private theorem extend_initial {q : ℕ} {D : Reader q} {T : List Bool} {a i j e : ℕ}
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (large : q * (a+T.length+1) + q*i ≤ j)
    (yes : ∃ v, Accepts D (headWord T a i) (headWord T a j) v) (k : ℕ) :
    ∃ v, Accepts D (headWord T a i) (headWord T a (j+k*e)) v := by
  obtain ⟨v,t,done,run⟩ := yes
  obtain ⟨s,l,r,m,n,eq,_,left,right⟩ := split_output run
    (y₁ := List.replicate (a+j) true) (y₂ := T) rfl
  have len := congrArg List.length eq
  simp only [headWord, List.length_append, List.length_replicate] at len
  have enough : q * (l.length+1) ≤ a+j := by
    have bound := Nat.mul_le_mul_left q (show l.length+1 ≤ a+T.length+1+i by omega)
    rw [Nat.mul_add q (a+T.length+1)] at bound
    omega
  obtain ⟨v',more⟩ := stretch D aligned D.init s l _ _ enough left k
  refine ⟨v'+n,t,done,?_⟩
  have full := Heads.append more right
  rw [← eq, Nat.add_assoc a j] at full
  exact full

/-- No accepting path can consume q first-tape symbols while both
heads are still in the two designated runs. -/
private theorem few_initial {q a e j m n : ℕ} {R : Rel} {T l r : List Bool}
    {D : Reader q} {s t : Fin q} (ok : Presents D R) (wf : WellFounded (Edge R))
    (tr : Trans R) (top : T.getLast? = some true) (he : 0 < e)
    (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (left : Path D D.init (List.replicate q true) (List.replicate j true) m s)
    (right : Path D s l r n t) (done : D.final t)
    (X : List.replicate a true ++ T = List.replicate q true ++ l)
    (Y : List.replicate (a+e) true ++ T = List.replicate j true ++ r) : False := by
  have hq : 0 < q := Nat.zero_lt_of_lt D.init.isLt
  obtain ⟨u,w,hu,uq,pump⟩ := ray left le_rfl
  have words (d : ℕ) : ∃ z, 0 < z ∧ bits z = headWord T a d := by
    apply of_bits
    unfold headWord
    rw [List.getLast?_append,top]
    rfl
  choose z pos spell using words
  let S (i j : ℕ) := R (z i) (z j)
  have iffS (i j : ℕ) : S i j ↔ ∃ v, Accepts D (headWord T a i) (headWord T a j) v := by
    rw [show S i j = R (z i) (z j) from rfl, ok _ _ (pos i) (pos j), spell, spell]
  have well : WellFounded (fun j i => S i j) :=
    Subrelation.wf (fun {j i} r => show Edge R (z j) (z i) from ⟨pos _,pos _,r⟩)
      (InvImage.wf z wf)
  have trans (i j k : ℕ) := tr (z i) (z j) (z k) (pos i) (pos j) (pos k)
  apply no_ray S trans well q (q * (a+T.length+1)) e
    hq (Nat.mul_pos hq (by omega)) he aligned
    _ e he (dvd_refl e) u w hu uq
  · intro k
    obtain ⟨v,path⟩ := pump k
    have full := Heads.append path right
    rw [Nat.add_comm q, Nat.add_comm j, List.replicate_add, List.replicate_add,
      List.append_assoc, List.append_assoc, ← X, ← Y] at full
    apply (iffS _ _).mpr
    refine ⟨v+n,t,done,?_⟩
    unfold headWord
    rw [← Nat.add_assoc a e, Nat.add_comm a (u*k), Nat.add_comm (a+e) (w*k),
      List.replicate_add, List.replicate_add (m := w*k),
      List.append_assoc, List.append_assoc]
    exact full
  · intro i j large hij k
    exact (iffS _ _).mpr (extend_initial aligned large ((iffS _ _).mp hij) k)

/-- Aligned growth of an initial run with a common high suffix is
rejected, with no charge for the suffix in the state count. -/
theorem rejects_initial {q a e x y : ℕ} {R : Rel} {T : List Bool}
    (D : Reader q) (ok : Presents D R) (wf : WellFounded (Edge R)) (tr : Trans R)
    (long : 2*q^2 ≤ a) (he : 0 < e) (aligned : ∀ d, 0 < d → d ≤ q → d ∣ e)
    (hx : 0 < x) (hy : 0 < y)
    (bx : bits x = List.replicate a true ++ T)
    (by' : bits y = List.replicate (a+e) true ++ T)
    (top : T.getLast? = some true) : ¬ R x y := by
  intro rel
  have hq : 0 < q := Nat.zero_lt_of_lt D.init.isLt
  have ha : q ≤ a := by
    have h := Nat.pow_le_pow_right hq (by decide : 1 ≤ 2)
    rw [pow_one] at h
    omega
  obtain ⟨v,t,done,run⟩ := (ok x y hx hy).mp rel
  rw [bx,by'] at run
  obtain ⟨s,l,r,m,n,X,_,left,right⟩ := split_output run
    (y₁ := List.replicate (a+e) true) (y₂ := T) rfl
  have unary (d : ℕ) (h : d ≤ q) (hle : d ≤ l.length) :
      l.take d = List.replicate d true := by
    have eq := congrArg (List.take d) X
    rwa [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      min_eq_left (by omega), List.take_append_of_le_length hle, eq_comm] at eq
  by_cases big : q ≤ l.length
  · have cutL := List.take_append_drop q l
    rw [unary q le_rfl big] at cutL
    obtain ⟨u,p,b,i,j,Y,_,pre,post⟩ := split_tape left cutL.symm
    have p1 : p = List.replicate p.length true := by
      have len := congrArg List.length Y
      rw [List.length_replicate,List.length_append] at len
      have eq := congrArg (List.take p.length) Y
      rwa [List.take_replicate, min_eq_left (by omega),List.take_append_length,eq_comm] at eq
    rw [p1] at pre
    apply few_initial ok wf tr top he aligned pre (Heads.append post right) done
    · rw [← List.append_assoc, cutL, X]
    · rw [← List.append_assoc, ← p1, Y]
  · have l1 := unary l.length (by omega) le_rfl
    rw [List.take_length] at l1
    rw [l1] at left
    obtain ⟨_,short⟩ := quadratic_period D a e l.length long aligned (by omega) _ _ m left
    rw [← l1] at short
    have loop : R x x := by
      rw [ok x x hx hx,bx]
      have path := Heads.append short right
      rw [← X] at path
      exact ⟨_,t,done,path⟩
    have irrefl : ∀ z, ¬ Edge R z z := by
      intro z
      induction z using wf.induction with
      | h z ih => exact fun hz => ih z hz hz
    exact irrefl x ⟨hx,hx,loop⟩

end SmallMachineRank.Tail
