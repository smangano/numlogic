import SmallMachineBound

/-!
# Scanner 14247 as a rewrite of gaps between ones

Claude's gap rules (MESSAGE_BOARD.md, 22 December 2026, 08:10 UTC).
Each digit in a gap list counts the zeros before the next one, reading
low bit first. The input ends just after its highest one. The final
partial group and the deletion of the first emission are handled separately.
-/

namespace SmallMachine14247
open SmallMachineSlow

theorem flushes : Flushes 14247 := by decide +kernel

def value : List Nat → Nat
  | [] => 0
  | g :: gs => 2^g * (1 + 2 * value gs)

/-- Prepend a zero at the low end. A zero above the highest one is invisible. -/
def widen : List Nat → List Nat
  | [] => []
  | g :: gs => (g+1) :: gs

def gaps (x : Nat) : List Nat :=
  if x = 0 then []
  else if x%2 = 0 then widen (gaps (x/2))
  else 0 :: gaps (x/2)
termination_by x
decreasing_by all_goals omega

theorem value_one (gs : List Nat) : value (0 :: gs) = 1 + 2 * value gs := by
  simp [value]

theorem value_shift (g : Nat) (gs : List Nat) :
    value ((g+1) :: gs) = 2 * value (g :: gs) := by
  simp only [value, Nat.pow_succ', Nat.mul_assoc]

theorem value_widen (gs : List Nat) : value (widen gs) = 2 * value gs := by
  cases gs with
  | nil => rfl
  | cons g gs => exact value_shift g gs

theorem value_gaps (x : Nat) : value (gaps x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [gaps]
    split
    · subst x; rfl
    have h := ih (x/2) (by omega)
    split
    · rw [value_widen, h]; omega
    · rw [value_one, h]; omega

theorem gaps_zero : gaps 0 = [] := by rw [gaps, if_pos rfl]

theorem gaps_even (x : Nat) : gaps (2*x) = widen (gaps x) := by
  by_cases hx : x = 0
  · subst x; rw [Nat.mul_zero, gaps_zero]; rfl
  rw [gaps, if_neg (by omega), if_pos (by omega), show 2*x/2 = x by omega]

theorem gaps_odd (x : Nat) : gaps (1 + 2*x) = 0 :: gaps x := by
  rw [gaps, if_neg (by omega), if_neg (by omega), show (1 + 2*x)/2 = x by omega]

theorem gaps_value (gs : List Nat) : gaps (value gs) = gs := by
  induction gs with
  | nil => exact gaps_zero
  | cons g gs ih =>
    induction g with
    | zero => rw [value_one, gaps_odd, ih]
    | succ g ihg => rw [value_shift, gaps_even, ihg]; rfl

/-- Raw output, before the lowest bit is discarded. In the empty case
the flush emits two ones. A final zero gap (one input bit 1) instead
emits only a zero, which disappears. -/
def rewriteGaps : List Nat → List Nat
  | [] => [0,0]
  | [0] => []
  | [1] => [0,0]
  | 0 :: j :: gs => (j+1) :: rewriteGaps gs
  | 1 :: j :: gs => 0 :: 0 :: j :: rewriteGaps gs
  | (g+2) :: gs => 0 :: 0 :: g :: rewriteGaps gs

def dropBit : List Nat → List Nat
  | [] => []
  | 0 :: gs => gs
  | (g+1) :: gs => g :: gs

def step (gs : List Nat) := dropBit (rewriteGaps gs)

theorem value_dropBit (gs : List Nat) : value (dropBit gs) = value gs / 2 := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    cases g with
    | zero => rw [dropBit, value_one]; omega
    | succ g => rw [dropBit, value_shift]; omega

private theorem even (q : State) (x : Nat) :
    scan 14247 q (2*x) =
      out 14247 q 0 + 2 * scan 14247 (next 14247 q 0) x := by
  rw [scan_step flushes, show low (2*x) = 0 from Fin.ext (by change 2*x%2 = 0; omega),
      show 2*x/2 = x by omega]

private theorem odd (q : State) (x : Nat) :
    scan 14247 q (1+2*x) =
      out 14247 q 1 + 2 * scan 14247 (next 14247 q 1) x := by
  rw [scan_step flushes, show low (1+2*x) = 1 from Fin.ext (by change (1+2*x)%2 = 1; omega),
      show (1+2*x)/2 = x by omega]

/-- In state 2 a whole gap and its terminating one pass through unchanged.
That one resets the scanner to state 0. -/
private theorem pass (g : Nat) (gs : List Nat)
    (ih : scan 14247 0 (value gs) = value (rewriteGaps gs)) :
    scan 14247 2 (value (g :: gs)) = value (g :: rewriteGaps gs) := by
  induction g with
  | zero =>
    rw [value_one, odd, value_one]
    change 1 + 2 * scan 14247 0 (value gs) = _
    rw [ih]
  | succ g ihg =>
    rw [value_shift, even, value_shift]
    change 0 + 2 * scan 14247 2 (value (g :: gs)) = _
    rw [Nat.zero_add, ihg]

theorem scan_value (gs : List Nat) :
    scan 14247 0 (value gs) = value (rewriteGaps gs) := by
  induction gs using rewriteGaps.induct with
  | case1 => decide +kernel
  | case2 => decide +kernel
  | case3 => decide +kernel
  | case4 j gs ih =>
    rw [value_one, odd, rewriteGaps, value_shift]
    change 0 + 2 * scan 14247 2 (value (j :: gs)) = _
    rw [Nat.zero_add, pass j gs ih]
  | case5 j gs ih =>
    rw [value_shift, value_one, even, odd, rewriteGaps, value_one, value_one]
    change 1 + 2 * (1 + 2 * scan 14247 2 (value (j :: gs))) = _
    rw [pass j gs ih]
  | case6 g gs ih =>
    rw [value_shift, value_shift, even, even, rewriteGaps, value_one, value_one]
    change 1 + 2 * (1 + 2 * scan 14247 2 (value (g :: gs))) = _
    rw [pass g gs ih]

theorem tick_value (gs : List Nat) : tick 14247 (value gs) = value (step gs) := by
  rw [tick, scan_value, step, value_dropBit]

theorem gaps_tick (x : Nat) : gaps (tick 14247 x) = step (gaps x) := by
  have h := congrArg gaps (tick_value (gaps x))
  rw [value_gaps, gaps_value] at h
  exact h

def evolve (gs : List Nat) : Nat → List Nat
  | 0 => gs
  | t+1 => step (evolve gs t)

theorem gaps_run (x t : Nat) : gaps (run 14247 x t) = evolve (gaps x) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, gaps_tick, ih, evolve]

theorem two_cycle : (List.range 3).map (run 14247 0) = [0,1,0] := by
  decide +kernel

theorem six_cycle : (List.range 7).map (run 14247 15) = [15,29,58,117,30,59,15] := by
  decide +kernel

end SmallMachine14247
