import SmallMachine13820

/-!
# Scanner 13820 enters the two-zero family

The high part of an input starts empty above its original width. Each
tick moves that cut down one place. A scan in *any* state preserves the
shape of the high part, including the final emissions on zero input.
-/

namespace SmallMachine13820
open SmallMachineSlow
open SmallMachinePump (run_add)
open SmallMachineRegular (width)

private theorem states (q : State) : q = 0 ∨ q = 1 ∨ q = 2 := by
  revert q
  decide +kernel

theorem Sparse.prepend {x : Nat} (hx : Sparse x) (n : Nat) : Sparse (ones n x) := by
  cases hx with
  | bare k => unfold M; rw [← ones_add]; exact .bare _
  | single a c => unfold W; rw [← ones_add]; exact .single _ _
  | double a b c hb => unfold D; rw [← ones_add]; exact .double _ _ _ hb

private theorem bare_scan (q : State) (c : Nat) : Sparse (scan 13820 q (M c)) := by
  rw [M, scan_ones]
  apply Sparse.prepend
  rcases states (turn q c) with h | h | h
  · rw [h, finish.1]; exact .single 0 1
  · rw [h, finish.2.1]; exact .bare 1
  · rw [h, finish.2.2]; exact .bare 0

private theorem bare_one (c : Nat) : scan 13820 1 (M c) = M (c+1) := by
  have h : turn 1 c = 1 := by unfold turn; split <;> rfl
  rw [M, scan_ones, h, finish.2.1]
  exact ones_snoc c 0

/-- State 2 creates a high zero exactly when c is odd. An even number
of ones before that scan preserves the odd spacing in this case. -/
private theorem spacing (n c : Nat) (hn : n%2 = 0) :
    Sparse (2 * ones n (scan 13820 2 (M c))) := by
  rw [M, scan_ones, ← ones_add]
  by_cases hc : c%2 = 0
  · rw [show turn 2 c = 2 by rw [turn, if_pos hc], finish.2.2]
    exact .single 0 (n+c)
  · rw [show turn 2 c = 0 by rw [turn, if_neg hc]; rfl, finish.1]
    exact .double 0 (n+c) 1 (by omega)

private theorem single_scan (q : State) (a c : Nat) :
    Sparse (scan 13820 q (W a c)) := by
  rw [W, scan_ones]
  apply Sparse.prepend
  rcases states (turn q a) with h | h | h
  · rw [h, zeroA, bare_one]
    exact .single 0 (c+1)
  · rw [h, zeroB]
    exact (bare_scan 2 c).prepend 1
  · rw [h, zeroC]
    exact spacing 0 c rfl

/-- When state 0 reads the first zero it erases the second. State 1
erases the first. State 2 keeps both because the odd intervening run
brings it to state 0, so the flush then adds only a one. -/
theorem sparse_scan {x : Nat} (hx : Sparse x) (q : State) :
    Sparse (scan 13820 q x) := by
  cases hx with
  | bare n => exact bare_scan q n
  | single a c => exact single_scan q a c
  | double a b c hb =>
    rw [D, scan_ones]
    apply Sparse.prepend
    rcases states (turn q a) with h | h | h
    · rw [h, W, replace_second]
      exact spacing (b+1) c (by omega)
    · rw [h, zeroB]
      exact (single_scan 2 b c).prepend 1
    · have h₂ : turn 2 b = 0 := by rw [turn, if_neg (by omega)]; rfl
      rw [h, zeroC, W, scan_ones, h₂, zeroA, bare_one]
      exact .double 0 b (c+1) hb

theorem Sparse.drop {x : Nat} (hx : Sparse x) : Sparse (x/2) := by
  have one (n y : Nat) : ones (n+1) y / 2 = ones n y := by rw [ones]; omega
  have zero (y : Nat) : ones 0 (2*y) / 2 = y := by rw [ones]; omega
  cases hx with
  | bare n =>
    cases n with
    | zero => exact .bare 0
    | succ n => rw [M, one]; exact .bare _
  | single a c =>
    cases a with
    | zero => rw [W, zero]; exact .bare _
    | succ a => rw [W, one]; exact .single _ _
  | double a b c hb =>
    cases a with
    | zero => rw [D, zero]; exact .single _ _
    | succ a => rw [D, one]; exact .double _ _ _ hb

theorem sparse_tick {x : Nat} (hx : Sparse x) : Sparse (tick 13820 x) :=
  (sparse_scan hx 0).drop

/-- Ignore the low m bits, where positions from the original input may remain. -/
def Tail : Nat → Nat → Prop
  | 0, x => Sparse x
  | m+1, x => Tail m (x/2)

theorem initial (x : Nat) : Tail (width x) x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst x; rw [width, if_pos rfl, Tail]; exact .bare 0
    rw [width, if_neg hx, Tail]
    exact ih (x/2) (by omega)

theorem scan_tail {m x : Nat} (hx : Tail m x) (q : State) :
    Tail m (scan 13820 q x) := by
  induction m generalizing x q with
  | zero => exact sparse_scan hx q
  | succ m ih =>
    rw [Tail] at hx ⊢
    have h := scan_step flushes q x
    have bit : out 13820 q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [show scan 13820 q x / 2 = scan 13820 (next 13820 q (low x)) (x/2) by omega]
    exact ih hx _

theorem advance {m x : Nat} (hx : Tail (m+1) x) : Tail m (tick 13820 x) := by
  rw [tick_step flushes]
  rw [Tail] at hx
  exact scan_tail hx _

theorem enter (x : Nat) : Sparse (run 13820 x (width x)) := by
  suffices ∀ m y, Tail m y → Sparse (run 13820 y m) from this _ _ (initial x)
  intro m
  induction m with
  | zero => exact fun _ h => h
  | succ m ih =>
    intro y h
    rw [Nat.add_comm, run_add]
    exact ih _ (advance h)

theorem sparse_after {x t : Nat} (ht : width x ≤ t) : Sparse (run 13820 x t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact enter x
  | succ k ih => exact sparse_tick ih

end SmallMachine13820
