import LevelTwoUniform
import LevelTwoFinite

/-!
# Optimal exponential scale for Level 2

Every reader may have its own pair of finite windows of arbitrary size.
In fact a single witness defeats the entire class at each state budget.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open CollatzDescent

def levelTwo (Q : ℕ) (rs : List Rank) := per Q rs ∧ ∀ R ∈ rs, SeesEnds R

/-- Even the seed can be chosen before choosing the reader. The finite
transition tables have a common window bound, whose size is immaterial. -/
theorem level_two_miss (Q : ℕ) (hq : 0 < Q) :
    ∃ s : ℕ, 0 < s ∧ s ≤ endLimit Q Q ∧ ∀ B : ℕ, ∃ x : ℕ,
      (∀ i ≤ s, B < iterate x i) ∧ width x < width (iterate x s) ∧
      ∀ R : Rank, R.states ≤ Q → SeesEnds R → ¬R.cmp x (iterate x s) := by
  obtain ⟨s,e,hs,cap,he,_,all⟩ := uniform_miss Q hq
  obtain ⟨m,hm,common⟩ := finite_windows Q
  refine ⟨s,hs,cap,?_⟩
  intro B
  obtain ⟨x,above,gain,miss⟩ := all m m B hm
  exact ⟨x,above,by omega,fun R ok localR => miss R ok (common R ok localR)⟩

theorem level_two_range (Q : ℕ) (hq : 0 < Q) :
    depth (byWidth Q) ≤ depth (levelTwo Q) ∧ depth (levelTwo Q) < endLimit Q Q := by
  have bd : BddAbove {r | Can (levelTwo Q) r} := by
    apply (bounded Q).mono
    rintro r ⟨rs,h,c⟩
    exact ⟨rs,h.1,c⟩
  obtain ⟨rs,h,c⟩ := attained (P := byWidth Q) (Q := Q)
    (by simp [byWidth,per]) (fun _ h => h.1)
  have lower : Can (levelTwo Q) (depth (byWidth Q)) :=
    ⟨rs,⟨h.1,fun R mem => ⟨1,0,width_is_level_two (h.2 R mem) _ _⟩⟩,c⟩
  refine ⟨le_csSup bd lower,?_⟩
  obtain ⟨ws,⟨budget,uses⟩,cover⟩ := attained (P := levelTwo Q) (Q := Q)
    (by simp [levelTwo,per]) (fun _ h => h.1)
  obtain ⟨s,hs,cap,all⟩ := level_two_miss Q hq
  obtain ⟨x,above,gain,miss⟩ := all 0
  apply Nat.lt_of_not_ge
  intro ge
  obtain ⟨R,mem,hit⟩ := cover x s (above 0 (Nat.zero_le _)) hs (cap.trans ge)
    (fun eq => gain.ne (congrArg width eq))
  exact miss R (budget R mem) (uses R mem) hit

/-- An explicit time for all three-state end readers, with no window sizes
specified. The ratio 3^10 / 2^16 is strictly between 7/8 and 1. -/
theorem three_state_miss (B : ℕ) :
    ∃ x : ℕ, (∀ i ≤ 10, B < iterate x i) ∧ width (iterate x 10) = width x + 6 ∧
      ∀ R : Rank, R.states ≤ 3 → SeesEnds R → ¬R.cmp x (iterate x 10) := by
  obtain ⟨m,hm,common⟩ := finite_windows 3
  have div : Nat.lcmUpto 3 ∣ 6 := by rw [Nat.lcmUpto_eq_prod_pow_log]; decide +kernel
  obtain ⟨x,a,large,above,fx,fy⟩ := below_orbit (s := 10) (e := 6) (h := 3)
    (by decide) (by decide) m m (B+2*3^2+m+m)
  obtain ⟨stay,gain,miss⟩ := framed_miss (by decide : 0 < 3) hm (by decide : 0 < 6)
    div large above (Or.inr ⟨fx,fy⟩)
  exact ⟨x,stay,gain,fun R ok localR => miss R ok (common R ok localR)⟩

theorem three_state_cap : depth (levelTwo 3) ≤ 9 := by
  obtain ⟨ws,⟨budget,uses⟩,cover⟩ := attained (P := levelTwo 3) (Q := 3)
    (by simp [levelTwo,per]) (fun _ h => h.1)
  obtain ⟨x,above,gain,miss⟩ := three_state_miss 0
  by_contra! h
  have diff : x ≠ iterate x 10 := by intro e; have := congrArg width e; omega
  obtain ⟨R,mem,hit⟩ := cover x 10 (above 0 (by decide)) (by decide) (by omega) diff
  exact miss R (budget R mem) (uses R mem) hit

/-- The lower bound comes from the width-only construction. -/
theorem level_two_exponential (M : ℕ) (hm : 0 < M) :
    2^M ≤ (M+1)*(depth (levelTwo (3*M))+1) ∧
    depth (levelTwo (3*M)) < 2^(27*M+1) := by
  obtain ⟨lo,hi⟩ := level_two_range (3*M) (by omega)
  refine ⟨(width_exponential M hm).1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right lo 1)),?_⟩
  rw [show 27*M+1 = (3*M+1)+8*(3*M) by omega,pow_add]
  exact hi.trans_le (Nat.mul_le_mul (Nat.sub_le _ _) (lcm_exp _))

end SmallMachineRank.Depth
