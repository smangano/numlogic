import SmallMachineRankCollision
import SmallMachineRankBudgetEntropy

/-!
# Surviving collisions through the entire input width

After a fixed pair coalesces at tick 34, the m free high bits prescribe
the common continuation. One last high bit fixes the width at m+35.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineFiveArithmetic Low

/-- Count the smaller member of each pair. The two residue classes are
disjoint, so no seed belongs to two pairs in this family. -/
noncomputable def pairStarts (n : ℕ) : Finset ℕ := by
  classical
  exact (survivors 1 n n).filter (fun x => x % 2^34 = 15231450875 ∧
    x+4 ∈ survivors 1 n n ∧
    Nat.repeat (rule false) 34 x = Nat.repeat (rule false) 34 (x+4))

@[simp] theorem mem_pairStarts {x n : ℕ} :
    x ∈ pairStarts n ↔ x ∈ survivors 1 n n ∧ x % 2^34 = 15231450875 ∧
    x+4 ∈ survivors 1 n n ∧
    Nat.repeat (rule false) 34 x = Nat.repeat (rule false) 34 (x+4) := by
  classical
  exact Finset.mem_filter

theorem pair_disjoint {n x y : ℕ} (hx : x ∈ pairStarts n) (hy : y ∈ pairStarts n) :
    x+4 ≠ y := by
  have := (mem_pairStarts.mp hx).2.1
  have := (mem_pairStarts.mp hy).2.1
  omega

private theorem make_pair {t n : ℕ}
    (size : width (collSeed t) = n ∧ width (collSeed t+4) = n)
    (safe : ∀ j ≤ n-34, collSeed t+4 ≤
      Nat.repeat (rule false) j (Nat.repeat (rule false) 34 (collSeed t))) :
    collSeed t ∈ pairStarts n := by
  obtain ⟨hi,lo,eq,_⟩ := collision_lift t
  refine mem_pairStarts.mpr ⟨mem_survivors.mpr ⟨size.1,by unfold collSeed; omega,?_⟩,
    ?_,mem_survivors.mpr ⟨size.2,by omega,?_⟩,eq⟩
  · intro j hj
    by_cases h : j ≤ 34
    · exact lo j h
    rw [show j = 34+(j-34) by omega,repeat_add]
    exact le_trans (by omega : collSeed t ≤ collSeed t+4) (safe _ (by omega))
  · unfold collSeed
    rw [Nat.add_mul_mod_self_left]
    decide
  · intro j hj
    by_cases h : j ≤ 34
    · exact hi j h
    rw [show j = 34+(j-34) by omega,repeat_add,← eq]
    exact safe _ (by omega)

/-- Extend both seeds together by choosing the common continuation. -/
private theorem realize_tail {m : ℕ} {w : List Bool} (len : w.length = m) :
    ∃ t, 2^m ≤ t ∧ t < 2^(m+1) ∧ parity (Nat.repeat (rule false) 34 (collSeed t)) m = w := by
  obtain ⟨j,small,par⟩ := realize 15231450875 34 (by decide) w
  rw [len] at small par
  refine ⟨j+2^m,by omega,by rw [Nat.pow_succ]; omega,?_⟩
  have e : parity (collSeed (j+2^m)) (34+m) = parity 15231450875 34 ++ w := by
    unfold collSeed
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.pow_add,
      ← Nat.mul_one (2^(34+m)),append_high,par]
  rw [parity_append] at e
  exact (List.append_inj e (by simp)).2

/-- At least one pair per ballot word, after reserving one extra tick. -/
theorem pair_count (m : ℕ) (hm : 2 ≤ m) :
    m.choose (threshold (m+1)) ≤ m * (pairStarts (35+m)).card := by
  have room : threshold (m+1) ≤ m := by have := threshold_high (m+1); omega
  have grow := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ m)).trans
    (threshold_pow (m+1))
  obtain ⟨S,many,good⟩ := ballot m (threshold (m+1)) (by omega) room grow
  refine many.trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.card_le_card_of_surjOn (fun x => parity (Nat.repeat (rule false) 34 x) m)
  intro w hw
  obtain ⟨len,cnt,rise⟩ := good w hw
  obtain ⟨t,lo,hi,par⟩ := realize_tail len
  refine ⟨collSeed t,make_pair (coll_width lo hi) ?_,par⟩
  intro j hj
  obtain ⟨safe,_,eq,_⟩ := collision_lift t
  exact ((safe 34 le_rfl).trans_eq eq.symm).trans (paid_ticks par cnt rise j (by omega))

theorem pair_exists (n : ℕ) (hn : 34 ≤ n) : 0 < (pairStarts n).card := by
  apply Finset.card_pos.mpr
  by_cases h : n ≤ 36
  · have small : ∀ t n : ℕ, (width (collSeed t) = n ∧ width (collSeed t+4) = n) →
        (∀ j : Fin (n-34+1), collSeed t+4 ≤ Nat.repeat (rule false) j.val
          (Nat.repeat (rule false) 34 (collSeed t))) → (pairStarts n).Nonempty :=
      fun t _ len check => ⟨collSeed t,make_pair len (fun j hj => check ⟨j,by omega⟩)⟩
    rcases (by omega : n = 34 ∨ n = 35 ∨ n = 36) with rfl|rfl|rfl
    · exact small 0 34 (by decide +kernel) (by decide +kernel)
    · exact small 1 35 (by decide +kernel) (by decide +kernel)
    · exact small 3 36 (by decide +kernel) (by decide +kernel)
  let m := n-35
  have hm : 2 ≤ m := by unfold m; omega
  have room : threshold (m+1) ≤ m := by have := threshold_high (m+1); omega
  have count := pair_count m hm
  rw [show 35+m = n by unfold m; omega] at count
  apply Finset.card_pos.mp
  have := Nat.choose_pos room
  by_contra! empty
  rw [show (pairStarts n).card = 0 by omega,Nat.mul_zero] at count
  omega

/-- One pair survives the full width and agrees at every tick from 34
onwards. In particular the surviving map fails to be injective for
every 34 ≤ i ≤ n, without any numerical search premise. -/
theorem survivor_not_injective {n i : ℕ} (lo : 34 ≤ i) (hi : i ≤ n) :
    ¬ Set.InjOn (Nat.repeat (rule false) i) (↑(survivors 1 n i) : Set ℕ) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (pair_exists n (by omega))
  obtain ⟨left,_,right,merge⟩ := mem_pairStarts.mp hx
  have sub : survivors 1 n n ⊆ survivors 1 n i := by
    intro z hz
    obtain ⟨len,pos,h⟩ := mem_survivors.mp hz
    exact mem_survivors.mpr ⟨len,pos,fun j hj => h j (hj.trans hi)⟩
  intro inj
  have eq : Nat.repeat (rule false) i x = Nat.repeat (rule false) i (x+4) := by
    rw [show i = 34+(i-34) by omega,repeat_add,repeat_add,merge]
  have := inj (sub left) (sub right) eq
  omega

end SmallMachineRank.Entropy
