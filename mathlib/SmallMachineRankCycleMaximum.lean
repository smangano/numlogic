import SmallMachineRankCycleFloor
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Detecting a maximum on a bounded orbit

A repetition among the first B+1 values supplies a complete cycle.
Choose the largest value between the two equal endpoints. It is a
maximum on the cycle whether or not the exhibited period is shortest.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic

def CycleMax (x : ℕ) : Prop :=
  0 < x ∧ ∃ t : ℕ, 0 < t ∧ Nat.repeat (rule false) t x = x ∧
    ∀ i < t, Nat.repeat (rule false) i x ≤ x

private theorem positive_tick {z : ℕ} (hz : 0 < z) (t : ℕ) :
    0 < Nat.repeat (rule false) t z := by
  induction t with
  | zero => exact hz
  | succ i ih =>
    let y := Nat.repeat (rule false) i z
    change 0 < rule false y
    change 0 < y at ih
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · rw [rule,if_pos h]; omega
    rw [show y = 2*(y/2)+1 by omega,shortcut]
    omega

private theorem lap_bound {x p M : ℕ} (pos : 0 < p)
    (back : Nat.repeat (rule false) p x = x)
    (bound : ∀ i < p, Nat.repeat (rule false) i x ≤ M) (t : ℕ) :
    Nat.repeat (rule false) t x ≤ M := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < p
    · exact bound t ht
    have h := ih (t-p) (by omega)
    rwa [show t = p+(t-p) by omega,repeat_add,back]

theorem CycleMax.bound {x : ℕ} (hx : CycleMax x) (t : ℕ) :
    Nat.repeat (rule false) t x ≤ x := by
  obtain ⟨_,_,pos,back,cap⟩ := hx
  exact lap_bound pos back cap t

private theorem repeat_within {z B : ℕ}
    (bound : ∀ t ≤ B, Nat.repeat (rule false) t z < B) :
    ∃ i j : ℕ, i < j ∧ j ≤ B ∧
      Nat.repeat (rule false) i z = Nat.repeat (rule false) j z := by
  let f : Fin (B+1) → Fin B := fun t =>
    ⟨Nat.repeat (rule false) t.val z,bound t.val (by omega)⟩
  obtain ⟨i,j,neq,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun h => neq (Fin.ext h)) with lt | gt
  · exact ⟨i.val,j.val,lt,by omega,congrArg Fin.val e⟩
  exact ⟨j.val,i.val,gt,by omega,congrArg Fin.val e.symm⟩

/-- The bound is required only through tick B. -/
theorem bounded_hits_cycle_by {z B : ℕ} (hz : 0 < z)
    (bound : ∀ t ≤ B, Nat.repeat (rule false) t z < B) :
    ∃ t ≤ B, CycleMax (Nat.repeat (rule false) t z) := by
  obtain ⟨i,j,lt,le,e⟩ := repeat_within bound
  let x := Nat.repeat (rule false) i z
  let p := j-i
  have hp : 0 < p := by unfold p; omega
  have back : Nat.repeat (rule false) p x = x := by
    unfold x p
    rw [← repeat_add,Nat.add_sub_of_le lt.le,e]
  obtain ⟨k,hk,best⟩ := Finset.exists_max_image (Finset.range p)
    (fun k => Nat.repeat (rule false) k x) ⟨0,Finset.mem_range.mpr hp⟩
  have cap := lap_bound hp back (fun r hr => best r (Finset.mem_range.mpr hr))
  refine ⟨i+k,?_,positive_tick hz _,p,hp,?_,?_⟩
  · rw [Finset.mem_range] at hk
    unfold p at hk
    omega
  · rw [repeat_add]
    change Nat.repeat (rule false) p (Nat.repeat (rule false) k x) = _
    rw [← repeat_add,Nat.add_comm k,repeat_add,back]
  intro r _
  rw [← repeat_add,Nat.add_assoc,repeat_add,repeat_add _ _ i k]
  exact cap (k+r)

theorem bounded_hits_cycle {z : ℕ} (hz : 0 < z)
    (bound : ∃ M : ℕ, ∀ t, Nat.repeat (rule false) t z ≤ M) :
    ∃ t : ℕ, CycleMax (Nat.repeat (rule false) t z) := by
  obtain ⟨M,cap⟩ := bound
  obtain ⟨t,_,hit⟩ := bounded_hits_cycle_by (B:=M+1) hz
    (fun t _ => Nat.lt_succ_of_le (cap t))
  exact ⟨t,hit⟩

/-- Every point reached from a cycle maximum leads back to it. -/
theorem CycleMax.returns {x : ℕ} (hx : CycleMax x) (i : ℕ) :
    ∃ r : ℕ, Nat.repeat (rule false) r (Nat.repeat (rule false) i x) = x := by
  obtain ⟨_,p,pos,loop,_⟩ := hx
  have back (k : ℕ) : Nat.repeat (rule false) (k*p) x = x := by
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [Nat.succ_mul,repeat_add,ih,loop]
  refine ⟨i*p-i,?_⟩
  rw [← repeat_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_right i pos),back]

/-- Membership needs a finite search only. Any repeated pair of
states on a cycle gives a return after the difference of their times. -/
theorem CycleMax.bounded (x : ℕ) :
    CycleMax x ↔ 0 < x ∧ ∃ t ≤ 2^width x, 0 < t ∧ Nat.repeat (rule false) t x = x ∧
      ∀ i < t, Nat.repeat (rule false) i x ≤ x := by
  constructor
  · intro hx
    have cap : x < 2^width x := by
      open SmallMachineU.EnvelopeLower Low in
        have h := value_bound (bits x)
        rwa [value_bits,bits_length] at h
    obtain ⟨i,j,lt,le,e⟩ := repeat_within (z:=x) (B:=2^width x)
      (fun r _ => lt_of_le_of_lt (hx.bound r) cap)
    obtain ⟨r,back⟩ := hx.returns i
    refine ⟨hx.1,j-i,by omega,by omega,?_,fun k _ => hx.bound k⟩
    have h : Nat.repeat (rule false) r (Nat.repeat (rule false) j x) = x := by
      rwa [← e]
    rw [← repeat_add] at back h
    rw [show j+r = i+r+(j-i) by omega,repeat_add,back] at h
    exact h
  rintro ⟨pos,t,_,ht,back,cap⟩
  exact ⟨pos,t,ht,back,cap⟩

/-- Distinct cycle maxima have disjoint forward orbits. -/
theorem CycleMax.eq_of_meet {x y i j : ℕ} (hx : CycleMax x) (hy : CycleMax y)
    (meet : Nat.repeat (rule false) i x = Nat.repeat (rule false) j y) : x = y := by
  obtain ⟨r,back⟩ := hx.returns i
  obtain ⟨s,other⟩ := hy.returns j
  have a := hy.bound (j+r)
  have b := hx.bound (i+s)
  rw [repeat_add,← meet,back] at a
  rw [repeat_add,meet,other] at b
  exact Nat.le_antisymm a b

/-- For an arbitrary cutoff, charge each maximum either to a positive
point at most cut or to a failure of width at most m. At most cut
cycles can fall into the first group. -/
theorem cycle_max_floor {R : Rel} (wf : WellFounded (Edge R)) (cut m : ℕ)
    (S : Finset ℕ) (maxima : ∀ x ∈ S, CycleMax x ∧ x < 2^m) :
    S.card ≤ cut + ∑ n ∈ Finset.range (m+1), (failures R cut n).card := by
  let A := Finset.Icc 1 cut
  let B := (Finset.range (m+1)).biUnion (failures R cut)
  let orbit (x : ℕ) := Set.range (fun i => Nat.repeat (rule false) i x)
  have pick (x : S) : ∃ z ∈ orbit x, z ∈ A ∪ B := by
    obtain ⟨hx,lt⟩ := maxima x x.property
    by_cases low : ∃ z ∈ orbit x, z ≤ cut
    · obtain ⟨z,⟨i,rfl⟩,le⟩ := low
      exact ⟨_,⟨i,rfl⟩,Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨positive_tick hx.1 i,le⟩))⟩
    have high (i : ℕ) : cut < Nat.repeat (rule false) i x :=
      Nat.lt_of_not_ge (fun le => low ⟨_,⟨i,rfl⟩,le⟩)
    obtain ⟨z,⟨i,eq⟩,minimal⟩ := wf.has_min (orbit x) ⟨_,⟨0,rfl⟩⟩
    change Nat.repeat (rule false) i x = z at eq
    have wide : width z ≤ m := by
      have cap : z ≤ 2^m-1 := by rw [← eq]; exact (hx.bound i).trans (by omega)
      have h := width_mono cap
      have e := High.span (by decide : 0 < 1) m
      rw [Nat.one_mul,Nat.sub_self,show width 0 = 0 by decide +kernel,Nat.zero_add] at e
      rwa [e] at h
    refine ⟨z,⟨i,eq⟩,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨width z,Finset.mem_range.mpr (Nat.lt_succ_of_le wide),mem_failures.mpr ?_⟩))⟩
    have hz : 0 < z := eq ▸ positive_tick hx.1 i
    refine ⟨rfl,fun t _ => ?_,fun t _ _ drop => ?_⟩
    · rw [← eq,← repeat_add]; exact high _
    exact minimal _ ⟨i+t,by simp only [repeat_add,eq]⟩ ⟨hz,positive_tick hz t,drop⟩
  let f (x : S) := Classical.choose (pick x)
  have hf (x : S) : f x ∈ orbit x ∧ f x ∈ A ∪ B := Classical.choose_spec (pick x)
  have card : S.card ≤ (A ∪ B).card := by
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn f (fun x _ => (hf x).2)
    intro x _ y _ eq
    obtain ⟨i,hi⟩ := (hf x).1
    obtain ⟨j,hj⟩ := (hf y).1
    exact Subtype.ext (CycleMax.eq_of_meet (i:=i) (j:=j)
      (maxima x x.property).1 (maxima y y.property).1 (hi.trans (eq.trans hj.symm)))
  have size : A.card = cut := by rw [Nat.card_Icc]; omega
  exact card.trans ((Finset.card_union_le A B).trans
    (Nat.add_le_add size.le Finset.card_biUnion_le))

end SmallMachineRank.Entropy
