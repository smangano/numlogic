import LevelTwo
import LevelTwoParity

/-!
# Coverage depth with both ends visible

The budget is per reader. Each family may choose its own finite bottom
window. With the same state budget, every width-based reader qualifies.
Even a two-state reader using just parity handles some orbit pairs missed
by all width-based readers of that budget. This last assertion is about
individual pairs, not the maximum depth.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open CollatzDescent

/-- A family can choose the bottom window as large as it wants. -/
def byWindows (Q k : ℕ) (rs : List Rank) : Prop :=
  per Q rs ∧ ∃ b : ℕ, ∀ R ∈ rs, EndsOnly k (fun _ => b) R

theorem width_is_level_two {R : Rank} (h : WidthBased R) (k : ℕ) (low : ℕ → ℕ) :
    EndsOnly k low R := by
  intro x y u v hx hy hu hv ne xu yv
  exact h x y u v hx hy hu hv ne xu.1 yv.1

/-- This bound also applies to bottom windows growing with the width. -/
theorem end_cap {rs : List Rank} {Q k r : ℕ} {low : ℕ → ℕ} (hk : 0 < k)
    (room : Leaves low (k+1+2*endLimit Q k)) (budget : per Q rs)
    (uses : ∀ R ∈ rs, EndsOnly k low R) (cover : Covers rs r) : r < endLimit Q k := by
  obtain ⟨s,e,hs,cap,he,_,f⟩ := end_misses Q k hk
  obtain ⟨x,above,gain,miss⟩ := f low room 0
  apply Nat.lt_of_not_ge
  intro ge
  have diff : x ≠ iterate x s := by
    intro eq
    have := congrArg width eq
    omega
  obtain ⟨R,mem,accept⟩ := cover x s (above 0 (Nat.zero_le _)) hs (cap.trans ge) diff
  exact miss R (budget R mem) (uses R mem) accept

theorem window_range (Q k : ℕ) (hk : 0 < k) :
    depth (byWidth Q) ≤ depth (byWindows Q k) ∧ depth (byWindows Q k) < endLimit Q k := by
  have bd : BddAbove {r | Can (byWindows Q k) r} := by
    apply (bounded Q).mono
    rintro r ⟨rs,h,c⟩
    exact ⟨rs,h.1,c⟩
  obtain ⟨rs,h,c⟩ := attained (P := byWidth Q) (Q := Q)
    (by simp [byWidth,per]) (fun _ h => h.1)
  have lower : Can (byWindows Q k) (depth (byWidth Q)) :=
    ⟨rs,⟨h.1,0,fun R mem => width_is_level_two (h.2 R mem) _ _⟩,c⟩
  obtain ⟨ws,⟨budget,b,uses⟩,cover⟩ := attained (P := byWindows Q k) (Q := Q)
    (by simp [byWindows,per]) (fun _ h => h.1)
  exact ⟨le_csSup bd lower,
    end_cap hk ⟨b+(k+1+2*endLimit Q k),fun _ h => h⟩ budget uses cover⟩

/-- Matching exponential scale in the per-reader budget at fixed k. -/
theorem window_exponential (M k : ℕ) (hm : 0 < M) (hk : 0 < k) :
    2^M ≤ (M+1)*(depth (byWindows (3*M) k)+1) ∧
    depth (byWindows (3*M) k) < 2^(k+1+24*M) := by
  obtain ⟨lo,hi⟩ := window_range (3*M) k hk
  refine ⟨(width_exponential M hm).1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right lo 1)),?_⟩
  rw [pow_add,show 24*M = 8*(3*M) by omega]
  exact hi.trans_le (Nat.mul_le_mul (Nat.sub_le _ _) (lcm_exp _))

def parityRank : Rank := ⟨2,oddEven,parity_makes⟩

theorem parity_ends (k : ℕ) : EndsOnly k (fun _ => 1) parityRank := by
  intro x y u v _ _ _ _ _ xu yv hit
  exact ⟨xu.2.1.symm.trans hit.1,yv.2.1.symm.trans hit.2⟩

theorem parity_not_width : ¬ WidthBased parityRank := by
  obtain ⟨x,s,_,_,_,_,cmp,reject⟩ := parity_separation 2 0
  intro h
  exact reject parityRank le_rfl h cmp

end SmallMachineRank.Depth
