import SmallMachineFiveArithmetic
import SmallMachineRegular

/-!
# Width and parity for the five-state rule U

The last one read on the odd branch always puts the carry in state 2.
Thus the scan of the upper part of an odd input emits two extra wires.
After accounting for the dropped low wire, every odd step gains one
wire and every positive even step loses one.
-/

namespace SmallMachineU
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineRegular

def U := SmallMachineFiveArithmetic.rule true

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => U (orbit x t)

/-- Number of odd inputs among the first t steps. -/
def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => ones x t + orbit x t % 2

def Converges (x : Nat) : Prop := ∃ t, orbit x t = 1

theorem orbit_add (x s t : Nat) : orbit x (s+t) = orbit (orbit x s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, orbit, ih, orbit]

theorem ones_add (x s t : Nat) : ones x (s+t) = ones x s + ones (orbit x s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, ones, ih, orbit_add, ones, Nat.add_assoc]

variable {x : Nat}

theorem positive (hx : 0 < x) : 0 < U x := by
  unfold U rule
  split
  · omega
  · unfold value
    change 0 < 3*(x/2) + 2 + _
    omega

theorem orbit_pos (hx : 0 < x) (t : Nat) : 0 < orbit x t := by
  induction t with
  | zero => exact hx
  | succ t ih => exact positive ih

/-- The scan has two extra high wires after any nonempty canonical
word. State 2 also produces those two wires on empty input. -/
theorem value_width (q : State) (x : Nat) (h : 0 < x ∨ q = 2) :
    width (value true q x) = width x + 2 := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases zero : x = 0
    · subst x
      have : q = 2 := h.resolve_left (by omega)
      subst q
      decide +kernel
    have next_ok : 0 < x/2 ∨ dest true q (low x) = 2 := by
      by_cases last : x = 1
      · subst x
        exact Or.inr ((by decide : ∀ r : State, dest true r (low 1) = 2) q)
      · exact Or.inl (by omega)
    have hi := ih (x/2) (by omega) _ next_ok
    have pos := width_pos.mp (show 0 < width (value true (dest true q (low x)) (x/2))
      by omega)
    have step := arithmetic true q (low x) (x/2)
    rw [show 2*(x/2)+(low x).val = x by simp only [low, Fin.val_mk]; omega] at step
    have bit : emit q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [width, if_neg (by omega), width.eq_1 x, if_neg zero,
      show value true q x / 2 = value true (dest true q (low x)) (x/2) by omega, hi]

theorem width_even (hx : 0 < x) (he : x%2 = 0) :
    width (U x) + 1 = width x := by
  rw [U, rule, if_pos he, width.eq_1 x, if_neg (by omega)]

theorem width_odd (ho : x%2 = 1) : width (U x) = width x + 1 := by
  rw [U, rule, if_neg (by omega), value_width _ _ (Or.inr rfl),
    width.eq_1 x, if_neg (by omega)]

theorem width_step (hx : 0 < x) : width (U x) + 1 = width x + 2*(x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rw [width_even hx he, he, Nat.mul_zero, Nat.add_zero]
  · rw [width_odd ho, ho]

theorem clock (hx : 0 < x) (t : Nat) :
    width (orbit x t) + t = width x + 2 * ones x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := width_step (orbit_pos hx t)
    rw [orbit, ones]
    omega

theorem converges_iff (hx : 0 < x) :
    Converges x ↔ ∃ t, width x + 2 * ones x t = t + 1 := by
  unfold Converges
  apply exists_congr
  intro t
  rw [← width_one (orbit_pos hx t), ← clock hx t]
  omega

end SmallMachineU
