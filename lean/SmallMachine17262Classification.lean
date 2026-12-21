import SmallMachine17262Descent
import SmallMachinePump

/-!
# The exact cycles and entry bound for machine 17262

On a nonempty word with ones in every even position the base-four digits
are all 1 or 3. The top digit swaps between 1 and 3. Every lower digit
is unchanged since the remaining higher word is odd. Outside that set
the position sum drops at every tick until the first visit.
-/

namespace SmallMachine17262
open SmallMachineSlow SmallMachineRegular SmallMachinePump

theorem run_positive {x : Nat} (hx : 0 < x) (t : Nat) : 0 < run 17262 x t := by
  induction t with
  | zero => exact hx
  | succ t ih => exact positive _ ih

theorem cycle_step {x : Nat} (h : EvenOnes x) :
    EvenOnes (tick 17262 x) ∧ tick 17262 (tick 17262 x) = x ∧
    (0 < x → tick 17262 x ≠ x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; simp [zero, empty]
    obtain ⟨lo, high⟩ := (evenOnes_iff (by omega)).mp h
    let u := x/4
    let d := x%4
    have hd : d = 1 ∨ d = 3 := by omega
    by_cases ht : u = 0
    · have e : x = 1 ∨ x = 3 := by omega
      have one : EvenOnes 1 := (evenOnes_iff (by decide)).mpr ⟨rfl, empty⟩
      have three : EvenOnes 3 := (evenOnes_iff (by decide)).mpr ⟨rfl, empty⟩
      rcases e with rfl | rfl <;>
        simp [show tick 17262 1 = 3 by decide +kernel,
              show tick 17262 3 = 1 by decide +kernel, one, three]
    have hu : 0 < u := by omega
    obtain ⟨nextGood,twice,ne⟩ := ih u (by omega) high
    have a : u%2 = 1 := ((evenOnes_iff hu).mp high).1
    have b := ((evenOnes_iff (positive u hu)).mp nextGood).1
    have diff := ne hu
    rw [show x = 4*u+d by omega, odd _ _ hd, if_neg (by omega),
        odd _ _ hd, if_neg (by omega), twice, odd_pair hd]
    exact ⟨nextGood, rfl, fun _ => by omega⟩

theorem reaches (x t : Nat) (ht : potential x ≤ t) :
    EvenOnes (run 17262 x t) := by
  suffices h : ¬ EvenOnes (run 17262 x t) →
      potential (run 17262 x t) + t ≤ potential x by
    apply Classical.byContradiction
    intro bad
    have := h bad
    have := potential_drop bad
    omega
  clear ht
  induction t with
  | zero => exact fun _ => Nat.le_refl _
  | succ t ih =>
    rw [run]
    intro bad
    have prev : ¬ EvenOnes (run 17262 x t) := fun h => bad (cycle_step h).1
    have := ih prev
    have := potential_drop prev
    omega

theorem settles (x t : Nat) (ht : potential x ≤ t) :
    run 17262 x (t+2) = run 17262 x t :=
  (cycle_step (reaches x t ht)).2.1

theorem settles_width (x t : Nat) (ht : width x * (width x - 1) / 2 ≤ t) :
    run 17262 x (t+2) = run 17262 x t :=
  settles x t (Nat.le_trans (potential_width x) ht)

/-- A positive return at any time forces membership in the displayed set. -/
theorem periodic_iff (x : Nat) :
    (∃ p, 0 < p ∧ run 17262 x p = x) ↔ EvenOnes x := by
  constructor
  · rintro ⟨p,hp,ret⟩
    have back (m : Nat) : run 17262 x (m*p) = x := by
      induction m with
      | zero => rw [Nat.zero_mul, run]
      | succ m ih => rw [Nat.succ_mul, run_add, ih, ret]
    have := reaches x _ (Nat.le_mul_of_pos_right (potential x) hp)
    rwa [back] at this
  · exact fun h => ⟨2, by decide, (cycle_step h).2.1⟩

theorem twice_iff (x : Nat) : run 17262 x 2 = x ↔ EvenOnes x :=
  ⟨fun h => (periodic_iff x).mp ⟨2, by decide, h⟩, fun h => (cycle_step h).2.1⟩

theorem fixed_iff (x : Nat) : tick 17262 x = x ↔ x = 0 := by
  constructor
  · intro eq
    have good := (periodic_iff x).mp ⟨1, by decide, eq⟩
    have := (cycle_step good).2.2
    omega
  · rintro rfl; exact zero

theorem period_two_iff (x : Nat) :
    (run 17262 x 2 = x ∧ tick 17262 x ≠ x) ↔ 0 < x ∧ EvenOnes x := by
  rw [twice_iff, ne_eq, fixed_iff, and_comm, Nat.pos_iff_ne_zero]

/-- All return times, including the fixed empty word. -/
theorem return_iff (x p : Nat) (hp : 0 < p) :
    run 17262 x p = x ↔ x = 0 ∨ (p%2 = 0 ∧ EvenOnes x) := by
  by_cases hz : x = 0
  · subst x
    have h (n : Nat) : run 17262 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [run, ih, zero]
    exact iff_of_true (h p) (Or.inl rfl)
  rw [or_iff_right hz]
  have back (h : EvenOnes x) (n : Nat) : run 17262 x (2*n) = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, run_add, ih, (twice_iff x).mpr h]
  constructor
  · intro ret
    have h := (periodic_iff x).mp ⟨p, hp, ret⟩
    refine ⟨?_, h⟩
    by_cases he : p%2 = 0
    · exact he
    rw [show p = 2*(p/2)+1 by omega, run, back h] at ret
    exact (hz ((fixed_iff x).mp ret)).elim
  · rintro ⟨he, h⟩
    rw [show p = 2*(p/2) by omega, back h]

end SmallMachine17262
