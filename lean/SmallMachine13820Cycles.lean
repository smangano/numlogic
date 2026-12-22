import SmallMachine13820Boundary
import SmallMachine13820Six

/-! # Every orbit on 13820 hits a block of 6k ones and repeats -/

namespace SmallMachine13820
open SmallMachineSlow SmallMachineBound
open SmallMachinePump (run_add)

theorem from_W {a : Nat} (ha : a%2 = 1) :
    ∃ t k, run 13820 (W a 1) t = M (6*k) := by
  let m := a/6
  have cases : a = 1+6*m ∨ a = 3+6*m ∨ a = 5+6*m := by dsimp [m]; omega
  rcases cases with h|h|h
  · refine ⟨6*m+2+(6*m+4),m+1,?_⟩
    rw [h, run_add, from_one, from_three]
  · exact ⟨6*m+4,m+1,by rw [h, from_three]⟩
  · refine ⟨6*m+6+1,m+1,?_⟩
    rw [h, run_add, from_five]
    exact M_odd (by omega)

private theorem even_block {n : Nat} (hn : n%2 = 0) :
    ∃ t k, run 13820 (M n) t = M (6*k) := by
  cases n with
  | zero => exact ⟨0,0,rfl⟩
  | succ a =>
    obtain ⟨t,k,h⟩ := from_W (a := a) (by omega)
    exact ⟨1+t,k,by rw [run_add, show run 13820 (M (a+1)) 1 = W a 1 from M_even hn, h]⟩

theorem from_M (n : Nat) : ∃ t k, run 13820 (M n) t = M (6*k) := by
  by_cases hn : n%2 = 0
  · exact even_block hn
  cases n with
  | zero => omega
  | succ a =>
    obtain ⟨t,k,h⟩ := even_block (n := a) (by omega)
    exact ⟨1+t,k,by rw [run_add, show run 13820 (M (a+1)) 1 = M a from M_odd (by omega), h]⟩

theorem reaches (x : Nat) : ∃ t k, run 13820 x t = M (6*k) := by
  obtain ⟨s,hs⟩ := boundary x
  have h : ∃ t k, run 13820 (run 13820 x s) t = M (6*k) := by
    rcases hs with ⟨n,hn⟩ | ⟨a,ha,e⟩
    · rw [hn]; exact from_M n
    · rw [e]; exact from_W ha
  obtain ⟨t,k,ht⟩ := h
  exact ⟨s+t,k,by rw [run_add, ht]⟩

theorem cycles : Cycles 13820 := by
  refine ⟨flushes, fun x => ?_⟩
  obtain ⟨t,k,h⟩ := reaches x
  exact ⟨t, t+(6*k+2), by omega, by rw [run_add, h, returns]⟩

end SmallMachine13820
