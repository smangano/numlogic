import SmallMachine1494BoundaryInvariant

/-!
# Two verified completions of boundary B of 1494

The driver in experiments/SmallMachine1494BoundaryB.py takes B from
the period-24 cycle C02 at cut 48. Claude's period-48 example D has
the same boundary, with the same upper integers, at cut 155.
-/

namespace SmallMachine1494BoundaryWitness
open ScannerDuality (Least steps)
open SmallMachine1494BoundaryInvariant

def C02 : Nat := 0x2c51ad79ef1bf331b4d6ca2f8b07eeded559
def D : Nat := 0x1628d6bcf78df998da6b6517c583f76f63da37d333a5b0d2ee8331869f10836

def codes : List Nat :=
  [2,1,2,5,1,3,1,0,0,0,0,1,2,1,2,0,1,3,1,0,0,0,0,1]

def B : Column := fun t =>
  let v := codes[t % 24]'(by change t % 24 < 24; omega)
  (⟨v / 2 % 3,by omega⟩,⟨v % 2,by omega⟩)

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem C02_return : steps M.tick C02 24 = C02 := by decide +kernel
theorem D_return : steps M.tick D 48 = D := by decide +kernel

private theorem check : ∀ i : Fin 48, column C02 48 i.val = B i.val ∧
    column D 155 i.val = B i.val ∧ high D 155 i.val = high C02 48 i.val := by
  decide +kernel


private theorem phase {a b : Nat} (e : a % 24 = b % 24) : B a = B b := by
  unfold B
  simp only [e]

/-- Read the boundary using the six-symbol encoding of the census. -/
theorem B_codes : ∀ i : Fin 24, 2*(B i.val).1.val + (B i.val).2.val =
    codes[i.val]'(show i.val < 24 from i.isLt) := by decide +kernel

theorem B_repeats : Repeats B 24 := fun _ => phase (by omega)

/-- Phase 3 is the unique entry in state C, so the boundary cannot
repeat early even though the upper integers repeat every 12 ticks. -/
theorem B_dvd {p : Nat} (r : Repeats B p) : 24 ∣ p := by
  have only : ∀ i : Fin 24, (B i.val).1 = 2 → i.val = 3 := by decide +kernel
  have e : B ((3+p)%24) = B 3 := (phase (by omega)).trans (r 3)
  have a := only ⟨(3+p)%24,by omega⟩ (congrArg Prod.fst e)
  change (3+p)%24 = 3 at a
  omega

private theorem both : steps M.tick C02 48 = C02 :=
  ScannerDuality.steps_mul C02_return 2

theorem C02_matches : column C02 48 = B := by
  funext t
  unfold column
  rw [ScannerDuality.Scanner.cycle_steps both t]
  exact (check ⟨t%48,by omega⟩).1.trans (phase (by change t%48%24 = t%24; omega))

theorem D_matches : column D 155 = B := by
  funext t
  unfold column
  rw [ScannerDuality.Scanner.cycle_steps D_return t]
  exact (check ⟨t%48,by omega⟩).2.1.trans (phase (by change t%48%24 = t%24; omega))

theorem high_matches : high D 155 = high C02 48 := by
  funext t
  unfold high
  rw [ScannerDuality.Scanner.cycle_steps D_return t, ScannerDuality.Scanner.cycle_steps both t]
  exact (check ⟨t%48,by omega⟩).2.2

theorem B_fits : Fits B (high C02 48) := C02_matches ▸ fits C02 48

/-- Every return to an integer carrying B entails a whole number of laps. -/
theorem laps {x h p : Nat} (cut : column x h = B) (ret : steps M.tick x p = x) :
    24 ∣ p := B_dvd (cut ▸ repeats ret h)

theorem C02_least : Least M.tick C02 24 :=
  ⟨by decide,C02_return,fun _ pos ret => Nat.le_of_dvd pos (laps C02_matches ret)⟩

private theorem D_changes : steps M.tick D 24 ≠ D := by decide +kernel

theorem D_least : Least M.tick D 48 := by
  refine ⟨by decide,D_return,fun d pos ret => ?_⟩
  have dv := laps D_matches ret
  have ne : d ≠ 24 := by intro e; apply D_changes; rwa [← e]
  omega

/-- The target of 48 ticks cannot be lowered. -/
theorem sharp {d : Nat} {L : Column → Prop} (inv : Invariant B L d) : 48 ∣ d :=
  inv.period_dvd D_least D_matches

theorem two_periods {x h p : Nat} {L : Column → Prop} (inv : Invariant B L 48)
    (cut : column x h = B) (least : Least M.tick x p) : p = 24 ∨ p = 48 := by
  have low := laps cut least.2.1
  have high := inv.period_dvd least cut
  have h₁ := Nat.le_of_dvd (by decide : 0 < 48) high
  have h₂ := least.1
  omega

end SmallMachine1494BoundaryWitness
