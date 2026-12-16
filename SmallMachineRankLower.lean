import SmallMachineRankCore

/-!
# Two blocks of unbounded finite descent are necessary

A sufficiently wide descendant gives an automaton loop after the upper
word has ended. Pumping supplies descendants of arbitrarily large width
and therefore arbitrarily large finite depth. Each earlier step on the
way to that upper word contributes another unit *above* those depths.

The argument is conditional on a regular transitive comparison decreasing
on all required steps. It does not assume termination or even well-foundedness.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU SmallMachineU.EnvelopeLower
open SmallMachineFiveArithmetic

/-- A tick can gain or lose at most one binary digit. -/
def UnitChange (F : Nat → Nat) : Prop :=
  ∀ x, width (F x) ≤ width x + 1 ∧ width x ≤ width (F x) + 1

variable {F : Nat → Nat} {R : Rel}

private theorem large {x : Nat} (h : 1 < width x) : 1 < x := by
  have pos := width_pos.mp (show 0 < width x by omega)
  have := width_one pos
  omega

/-- A word with more than n bits has at least n steps before reaching
one, so any decreasing comparison supplies a descending chain of length n. -/
theorem finite_depth (step : UnitChange F) (drop : Drops F R)
    (n x : Nat) (h : n < width x) : Depth R n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    have := (step x).2
    exact ⟨F x, width_pos.mp (by omega),drop x (large (by omega)),ih _ (by omega)⟩

/-- Pump only the second word. Every pumped word still ranks below x,
and the width law supplies a long chain starting at that word. -/
theorem omega_at_gap {q : Nat} (D : DFA Bool q)
    (correct : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (step : UnitChange F) (drop : Drops F R) {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (ry : R x y) (gap : width x + q ≤ width y) :
    Above R 0 x := by
  have many (n : Nat) : ∃ z, R x z ∧ width y + n ≤ width z := by
    induction n with
    | zero => exact ⟨y,ry,Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨z,rz,big⟩ := ih
      have pos := width_pos.mpr hy
      obtain ⟨w,hw,long⟩ := longer_word D (bits x) z
        ((correct x z hx (width_pos.mp (by omega))).mpr rz) (by rw [bits_length]; omega)
      exact ⟨w,(correct x w hx (width_pos.mp (by omega))).mp hw,by omega⟩
  rw [Above]
  intro n
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨z,rz,long⟩ := many (n+1)
    exact ⟨z,width_pos.mp (by omega),rz,finite_depth step drop _ _ (by omega)⟩

private theorem front (F : Nat → Nat) (t x : Nat) :
    Nat.repeat F (t+1) x = Nat.repeat F t (F x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.repeat,ih]; rfl

private theorem ceiling (step : UnitChange F) (x t : Nat) :
    width (Nat.repeat F t x) ≤ width x + t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.repeat]
    have := (step (Nat.repeat F t x)).1
    omega

/-- If the final width exceeds t+1, no state in this t-step segment
could have been one, even if every subsequent tick gained a digit. -/
private theorem segment (step : UnitChange F) (tr : Trans R) (drop : Drops F R)
    (x t : Nat) (length : 0 < t) (big : t + 1 < width (Nat.repeat F t x)) :
    R x (Nat.repeat F t x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    have start : 1 < x := large (by have := ceiling step x (t+1); omega)
    rw [front] at big ⊢
    cases t with
    | zero => exact drop x start
    | succ t =>
      have middle : 0 < F x := width_pos.mp (by have := ceiling step (F x) (t+1); omega)
      exact tr _ _ _ (by omega) middle (width_pos.mp (by omega)) (drop x start)
        (ih _ (by omega) (by omega))

/-- A gap of q+n bits forces height at least ω+n at the initial word.
Only the last of those n steps needs an independently pumped fiber. -/
theorem above_at_gap {q : Nat} (D : DFA Bool q)
    (correct : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (step : UnitChange F) (tr : Trans R) (drop : Drops F R) (n x t : Nat)
    (gap : width x + q + n ≤ width (Nat.repeat F t x))
    (big : t + 1 < width (Nat.repeat F t x)) : Above R n x := by
  have hq := D.init.isLt
  induction n generalizing x t with
  | zero =>
    have ceil := ceiling step x t
    exact omega_at_gap D correct step drop (width_pos.mp (by omega)) (width_pos.mp (by omega))
      (segment step tr drop x t (by omega) big) gap
  | succ n ih =>
    cases t with
    | zero => rw [Nat.repeat] at gap; omega
    | succ t =>
      have start : 1 < x := large (by have := ceiling step x (t+1); omega)
      rw [front] at gap big
      have := (step x).1
      have pos : 0 < F x := width_pos.mp (by have := ceiling step (F x) t; omega)
      exact ⟨F x,pos,drop x start,ih _ t (by omega) (by omega)⟩

/-- The lower bound needs arbitrarily large excursions finishing
at a width greater than the elapsed time plus one. -/
theorem lower_of_excursions (step : UnitChange F)
    (excursions : ∀ d, ∃ x t, width x + d ≤ width (Nat.repeat F t x) ∧
      t+1 < width (Nat.repeat F t x))
    (reg : Regular R) (tr : Trans R) (drop : Drops F R) : Lower R := by
  obtain ⟨q,D,ok⟩ := reg
  intro n
  obtain ⟨x,t,gap,big⟩ := excursions (q+n)
  have := ceiling step x t
  exact ⟨x,width_pos.mp (by omega),above_at_gap D ok step tr drop n x t (by omega) big⟩

theorem u_unit : UnitChange U := by
  intro x
  by_cases z : x = 0
  · subst x; decide +kernel
  have := width_step (show 0 < x by omega)
  omega

theorem u_excursion (n : Nat) : width (Nat.repeat U n (2^n-1)) = 2*n := by
  have run (t : Nat) : Nat.repeat U t (2^n-1) = orbit (2^n-1) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.repeat,ih]; rfl
  rw [run,mersenne_width]

theorem u_lower (reg : Regular R) (tr : Trans R) (drop : Drops U R) : Lower R := by
  apply lower_of_excursions u_unit _ reg tr drop
  intro d
  refine ⟨2^(d+2)-1,d+2,?_⟩
  rw [u_excursion,mersenne_width_input]
  omega

private theorem width_mono {x y : Nat} (le : x ≤ y) : width x ≤ width y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases z : x = 0
    · subst x; rw [width,if_pos rfl]; omega
    rw [width,if_neg z,width.eq_1 y,if_neg (by omega)]
    have := ih (y/2) (by omega) (x:=x/2) (by omega)
    omega

theorem collatz_unit : UnitChange (rule false) := by
  intro x
  by_cases z : x = 0
  · subst x; decide +kernel
  have bounds : x/2 ≤ rule false x ∧ rule false x ≤ 2*x := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [rule, if_pos h]; omega
    rw [show x = 2*(x/2)+1 by omega,shortcut]
    omega
  have a := width_mono bounds.1
  have b := width_mono bounds.2
  rw [width.eq_1 (2*x),if_neg (by omega),show 2*x/2 = x by omega] at b
  have c : width x = width (x/2)+1 := by rw [width,if_neg z]
  omega

theorem collatz_excursion (m : Nat) :
    3*m ≤ width (Nat.repeat (rule false) (2*m) (2^(2*m)-1)) := by
  rw [shortcut_mersenne]
  have power : 2^(3*m) ≤ 3^(2*m) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have wide := width_mono (Nat.sub_le_sub_right power 1)
  rw [mersenne_width_input] at wide
  exact wide

theorem collatz_lower (reg : Regular R) (tr : Trans R) (drop : Drops (rule false) R) :
    Lower R := by
  apply lower_of_excursions collatz_unit _ reg tr drop
  intro d
  refine ⟨2^(2*(d+2))-1,2*(d+2),?_⟩
  rw [mersenne_width_input]
  have := collatz_excursion (d+2)
  omega

end SmallMachineRank
