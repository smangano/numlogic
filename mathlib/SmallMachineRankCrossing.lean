import SmallMachineRankDistance
import SmallMachineRankCycleMaximum

/-!
# A sparse set meeting every positive orbit

Mark the maximum of each cycle. At width m also mark the first
arrival at that width from each seed with at most m/k bits. An
n-bit start must reach width kn or repeat a value below that width.
Each small seed accounts for at most one crossing at a given width.
-/

namespace SmallMachineRank.Entropy

open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower Low

private theorem width_bound {x m : ℕ} (h : width x ≤ m) : x < 2^m := by
  have lt := value_bound (bits x)
  rw [value_bits, bits_length] at lt
  exact lt.trans_le (Nat.pow_le_pow_right (by decide) h)

/-- A first arrival from a short positive seed. All preceding widths
are strictly smaller than the destination width. -/
def Crossing (k x : ℕ) : Prop :=
  ∃ z t : ℕ, 0 < z ∧ width z ≤ width x / k ∧
    Nat.repeat (rule false) t z = x ∧
    ∀ i < t, width (Nat.repeat (rule false) i z) < width x

/-- A small seed contributes at most one first arrival at each width. -/
theorem crossing_card (k m : ℕ) :
    (markersAt (Crossing k) m).card ≤ 2^(m/k) := by
  classical
  let S := markersAt (Crossing k) m
  have repr (x : S) :
      ∃ z t : ℕ, z < 2^(m/k) ∧ Nat.repeat (rule false) t z = x.val ∧
        ∀ i < t, width (Nat.repeat (rule false) i z) < m := by
    obtain ⟨_,h,z,t,_,small,eq,first⟩ := mem_markersAt.mp x.property
    rw [h] at small first
    exact ⟨z,t,width_bound small,eq,first⟩
  let seed (x : S) := Classical.choose (repr x)
  have spec (x : S) :
      ∃ t : ℕ, seed x < 2^(m/k) ∧ Nat.repeat (rule false) t (seed x) = x.val ∧
        ∀ i < t, width (Nat.repeat (rule false) i (seed x)) < m :=
    Classical.choose_spec (repr x)
  have inj : Function.Injective seed := by
    intro x y e
    obtain ⟨t,_,xt,first⟩ := spec x
    obtain ⟨u,_,yu,early⟩ := spec y
    rw [e] at xt first
    rcases Nat.lt_trichotomy t u with lt | eq | gt
    · have h := early t lt
      rw [xt, (mem_markersAt.mp x.property).2.1] at h
      omega
    · rw [eq] at xt
      exact Subtype.ext (xt.symm.trans yu)
    · have h := first u gt
      rw [yu, (mem_markersAt.mp y.property).2.1] at h
      omega
  have sub : S.attach.image seed ⊆ Finset.range (2^(m/k)) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,lt,_⟩ := spec x
    exact Finset.mem_range.mpr lt
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_attach, Finset.card_range] at h
  exact h

/-- First-arrival membership admits a bounded test. The trajectory
before the crossing cannot contain the same value at two times. -/
theorem crossing_bounded (k x : ℕ) :
    Crossing k x ↔
      ∃ z < 2^(width x/k), ∃ t ≤ 2^width x,
        0 < z ∧ width z ≤ width x / k ∧ Nat.repeat (rule false) t z = x ∧
          ∀ i < t, width (Nat.repeat (rule false) i z) < width x := by
  constructor
  · rintro ⟨z,t,hz,small,eq,first⟩
    refine ⟨z,width_bound small,t,?_,hz,small,eq,first⟩
    let f (i : ℕ) := Nat.repeat (rule false) i z
    have no_repeat (i j : ℕ) (ij : i < j) (jt : j < t) (same : f i = f j) : False := by
      have eq' : f (i+(t-j)) = x := by
        unfold f at *
        rw [repeat_add, same, ← repeat_add, Nat.add_sub_of_le jt.le, eq]
      have h := first (i+(t-j)) (by omega)
      change width (f _) < _ at h
      rw [eq'] at h
      omega
    have into : Set.MapsTo f (↑(Finset.range t)) (↑(Finset.range (2^width x))) := by
      intro i hi
      exact Finset.mem_range.mpr (width_bound (first i (Finset.mem_range.mp hi)).le)
    have inj : Set.InjOn f (↑(Finset.range t)) := by
      intro i hi j hj same
      rcases Nat.lt_trichotomy i j with lt | e | gt
      · exact False.elim (no_repeat i j lt (Finset.mem_range.mp hj) same)
      · exact e
      · exact False.elim (no_repeat j i gt (Finset.mem_range.mp hi) same.symm)
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f into inj
  · rintro ⟨z,_,t,_,p⟩
    exact ⟨z,t,p⟩


/-- Include a cycle maximum to meet every orbit that repeats before
it reaches the target width. -/
def marked (k x : ℕ) : Prop := CycleMax x ∨ Crossing k x

/-- Starting from n bits, the first 2^(kn) ticks suffice to find a mark.
The values visited through this hit have at most kn bits. -/
theorem crossing_hits_by {k z : ℕ} (hk : 2 ≤ k) (hz : 0 < z) :
    ∃ t ≤ 2^(k*width z), marked k (Nat.repeat (rule false) t z) ∧
      ∀ i ≤ t, width (Nat.repeat (rule false) i z) ≤ k*width z := by
  let m := k*width z
  let y (i : ℕ) := Nat.repeat (rule false) i z
  have start : width z < m :=
    Nat.lt_of_lt_of_le (show width z < 2*width z by have := width_pos.mpr hz; omega)
      (Nat.mul_le_mul_right _ hk)
  by_cases reach : ∃ t : ℕ, t ≤ 2^m ∧ m ≤ width (y t)
  · let t := Nat.find reach
    have ht : t ≤ 2^m ∧ m ≤ width (y t) := Nat.find_spec reach
    have first (i : ℕ) (lt : i < t) : width (y i) < m :=
      Nat.lt_of_not_ge fun ge => Nat.find_min reach lt ⟨lt.le.trans ht.1,ge⟩
    have exact_width : width (y t) = m := by
      apply Nat.le_antisymm _ ht.2
      cases e : t with
      | zero => exact start.le
      | succ i =>
        have h := first i (by omega)
        change width (rule false (y i)) ≤ m
        exact (collatz_unit _).1.trans h
    refine ⟨t,ht.1,Or.inr ⟨z,t,hz,?_,rfl,?_⟩,?_⟩
    · change width z ≤ width (y t) / k
      rw [exact_width, Nat.le_div_iff_mul_le (by omega : 0 < k), Nat.mul_comm]
    · intro i h
      change width (y i) < width (y t)
      rw [exact_width]
      exact first i h
    · intro i h
      rcases Nat.eq_or_lt_of_le h with eq | lt
      · exact eq.symm ▸ exact_width.le
      exact (first i lt).le
  · have below (i : ℕ) (hi : i ≤ 2^m) : width (y i) < m :=
      Nat.lt_of_not_ge fun ge => reach ⟨i,hi,ge⟩
    obtain ⟨t,ht,cycle⟩ := bounded_hits_cycle_by (B:=2^m) hz
      (fun i hi => width_bound (below i hi).le)
    exact ⟨t,ht,Or.inl cycle,fun i le => (below i (le.trans ht)).le⟩

theorem crossing_hits {k : ℕ} (hk : 2 ≤ k) : HitsAll (marked k) := by
  intro z hz
  obtain ⟨t,_,hit,_⟩ := crossing_hits_by hk hz
  exact ⟨t,hit⟩

theorem crossing_distance {k z : ℕ} (hk : 2 ≤ k) (hz : 0 < z) :
    distance (marked k) z ≤ 2^(k*width z) ∧
      ∀ i ≤ distance (marked k) z, width (Nat.repeat (rule false) i z) ≤ k*width z := by
  obtain ⟨t,ht,hit,small⟩ := crossing_hits_by hk hz
  have early := distance_min hit
  exact ⟨early.trans ht,fun i le => small i (le.trans early)⟩

/-- The cost beyond the marked cycle maxima is bounded by the number
of possible short starts. This estimate holds at each individual width. -/
theorem crossing_failures {k : ℕ} (hk : 2 ≤ k) (cut m : ℕ) :
    (failures (distanceOrder (marked k)) cut m).card ≤
      (markersAt CycleMax m).card + 2^(m/k) := by
  have cover : markersAt (marked k) m ⊆
      markersAt CycleMax m ∪ markersAt (Crossing k) m := by
    intro x hx
    obtain ⟨pos,len,hit⟩ := mem_markersAt.mp hx
    rcases hit with cycle | cross
    · exact Finset.mem_union.mpr (Or.inl (mem_markersAt.mpr ⟨pos,len,cycle⟩))
    exact Finset.mem_union.mpr (Or.inr (mem_markersAt.mpr ⟨pos,len,cross⟩))
  apply (distance_failure_bound (crossing_hits hk) cut m).trans
  apply (Finset.card_le_card cover).trans
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (crossing_card k m) _)

end SmallMachineRank.Entropy
