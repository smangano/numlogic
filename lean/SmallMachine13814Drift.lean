import SmallMachine13814Gap

/-!
# No drift in the reduced 13814 system

After the gap falls to at most one and all B ticks read the same bit
above the barrier, Claude's transition rule uses only the phase,
height modulo ten and gap. Keep the full signed height so equality detects
a genuine return, including zero net height change. Negative heights
are allowed in this auxiliary walk to make translation exact.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

/-- Phase, signed barrier height and gap. -/
abbrev Frame := Phase × Int × Nat

def move (d : Bit) (s : Frame) : Frame :=
  let (i,h,g) := s
  let a := refState i (h%10).toNat
  let arr := if g = 0 then a else if a = 1 then 2 else 1
  if arr = 2 then (i+1,h-1,0)
  else (i+1,h+1,if d = 1 then g else 1-g)

def walk (d : Bit) (s : Frame) : Nat → Frame
  | 0 => s
  | t+1 => move d (walk d s t)

private def shiftHeight (k : Int) (s : Frame) : Frame :=
  (s.1,s.2.1 + 10*k,s.2.2)

private theorem shift_move (d : Bit) (k : Int) (s : Frame) :
    move d (shiftHeight k s) = shiftHeight k (move d s) := by
  obtain ⟨i,h,g⟩ := s
  simp only [move, shiftHeight, show (h+10*k)%10 = h%10 by omega]
  generalize (if g = 0 then refState i (h%10).toNat
    else if refState i (h%10).toNat = 1 then 2 else 1) = arr
  split <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

private theorem shift_walk (d : Bit) (k : Int) (s : Frame) (t : Nat) :
    walk d (shiftHeight k s) t = shiftHeight k (walk d s t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk, ih, shift_move, walk]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem finite_walk_eq : ∀ d : Bit, ∀ i : Phase, ∀ r : Fin 10, ∀ g : Bit,
    (i.val+r.val)%2 = 1 →
    walk d (i,↑r.val,g.val) 15 = walk d (i,↑r.val,g.val) 9 := by
  decide +kernel

/-- The 120 parity-compatible reduced states return after six steps
starting at tick nine, with the same signed height. -/
theorem walk_eq (d : Bit) (i : Phase) (b g : Nat) (f : (i.val+b)%2 = 1) (sm : g ≤ 1) :
    walk d (i,↑b,g) 15 = walk d (i,↑b,g) 9 := by
  have e := finite_walk_eq d i ⟨b%10, by omega⟩ ⟨g, by omega⟩ (by dsimp; omega)
  have lifted := congrArg (shiftHeight (↑(b/10))) e
  rw [← shift_walk, ← shift_walk] at lifted
  have base : shiftHeight (↑(b/10)) (i,↑(b%10),g) = (i,↑b,g) := by
    simp only [shiftHeight, Prod.mk.injEq, true_and, and_true]
    omega
  dsimp only at lifted
  rw [base] at lifted
  exact lifted

end SmallMachine13814.Sync
