import SmallMachine1494LookaheadRounds

/-!
# The 000 / 21 delay control, computed by the kernel

Index the game by the actual k-bit window. Rebuilding the index before
consulting an earlier round lets identical subproblems share reductions
without carrying the full syntax of each input history.
-/

namespace SmallMachine1494Symbolic.Delay.Packed

private def tab : Nat → (Nat → Nat) → Nat → Nat
  | 0, f, i => if i = 0 then f 0 else f i
  | n+1, f, i => if i < 2^n then tab n f i
                  else tab n (fun j => f (2^n+j)) (i-2^n)

private theorem tab_eq (k : Nat) (f : Nat → Nat) (i : Nat) : tab k f i = f i := by
  induction k generalizing f i with
  | zero => rw [tab]; split <;> simp_all
  | succ k ih =>
    rw [tab]
    split
    · exact ih f i
    · rw [ih, Nat.add_sub_of_le (by omega : 2^k ≤ i)]

private def replay (d k : Nat) : Nat → Nat → Nat
  | 0, _ => 2^(2^d)-1
  | n+1, i => tab k (fun j =>
      move d (replay d k n) j &&& move d (replay d k n) (j + 2^k)) i

private theorem replay_eq (d k n : Nat) : win d k n = replay d k n := by
  induction n with
  | zero => funext i; rfl
  | succ n ih =>
    funext i
    rw [win, replay, tab_eq, ih]

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem fourteen_online : Ahead 14 0 [0,0,0] [2,1] := by
  apply ahead_of_win 14 0 6
  rw [replay_eq, replay_eq]
  decide +kernel

theorem fifteen_five_fails : ¬ Ahead 15 5 [0,0,0] [2,1] := by
  apply no_ahead_of_win_zero (n := 20) (w := [true,true,false,true,true]) rfl
  rw [replay_eq]
  decide +kernel

theorem fifteen_six_works : Ahead 15 6 [0,0,0] [2,1] := by
  apply ahead_of_win 15 6 16
  rw [replay_eq, replay_eq]
  decide +kernel

theorem fifteen_iff (k : Nat) : Ahead 15 k [0,0,0] [2,1] ↔ 6 ≤ k :=
  ⟨fun h => Nat.le_of_not_gt (fun lt => fifteen_five_fails (h.more (by omega))),
    fifteen_six_works.more⟩

/-- Exact for every lift depth and every finite number of visible choices.
At depth 16 the branch itself fails, independently of visibility. -/
theorem control_iff (d k : Nat) :
    Ahead d k [0,0,0] [2,1] ↔ d ≤ 14 ∨ (d = 15 ∧ 6 ≤ k) := by
  by_cases small : d ≤ 14
  · exact iff_of_true ((fourteen_online.shallower small).more (Nat.zero_le k)) (.inl small)
  by_cases mid : d = 15
  · subst d
    simpa using fifteen_iff k
  exact iff_of_false (control_no_delay d k (by omega)) (by omega)

end SmallMachine1494Symbolic.Delay.Packed
