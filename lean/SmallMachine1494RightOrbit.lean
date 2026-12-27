import SmallMachine1494RightBand
import SmallMachine1494BoundaryWitness

/-!
# The band of highest differing bits on a periodic orbit of 1494

Claude's profile argument (MESSAGE_BOARD.md, 26 December 2026, 22:23 UTC).
For any lag that does not return the integer, the two tracks differ at
every tick. The highest differing bit is the top set bit of their XOR.
At half the least period the tracks exchange places after just one lap,
so the bound uses the half-period.
-/

namespace SmallMachine1494RightOrbit
open ScannerDuality (steps steps_add steps_mul Periodic Least)
open SmallMachine1494BoundaryInvariant (M)
open SmallMachine1494BoundaryWitness (D D_least)
open SmallMachine1494Propagation (bit bit_rule)
open SmallMachine1494RightWall (Track Back Evolves Peaks lap)

def track (x : Nat) : Track := fun t i => bit x i t

/-- Zero-based height, used only when the two integers differ. -/
def profile (x l t : Nat) : Nat :=
  (steps M.tick x t ^^^ steps M.tick x (t+l)).log2

private theorem xor_peak {u v : Nat} (ne : u ≠ v) :
    let h := (u ^^^ v).log2
    u.testBit h ≠ v.testBit h ∧ ∀ j, h < j → u.testBit j = v.testBit j := by
  have nz : u ^^^ v ≠ 0 := by
    intro e
    have eq := congrArg (u ^^^ ·) e
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at eq
    exact ne eq.symm
  constructor
  · intro e
    have top := Nat.testBit_log2 nz
    rw [Nat.testBit_xor,e,Bool.xor_self] at top
    contradiction
  · intro j hj
    have clear := Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp hj)
    rw [Nat.testBit_xor] at clear
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ clear

variable {x l p g : Nat}

/-- If the tracks ever met, advancing to a multiple of the period would
give a return at lag l. Thus each tick has a highest differing bit. -/
theorem peaks (cy : Periodic M.tick x) (bad : steps M.tick x l ≠ x) :
    Peaks (track x) (fun t => track x (t+l)) (profile x l) := by
  obtain ⟨p,pos,ret⟩ := cy
  intro t
  apply xor_peak
  intro meet
  have le := Nat.le_mul_of_pos_right t pos
  apply bad
  calc
    _ = steps M.tick x (t*p+l) := by rw [steps_add,steps_mul ret]
    _ = steps M.tick x (t+l+(t*p-t)) := by rw [show t*p+l = t+l+(t*p-t) by omega]
    _ = x := by rw [steps_add,← meet,← steps_add,Nat.add_sub_of_le le,steps_mul ret]

theorem run (x : Nat) : Evolves (track x) := fun t i => bit_rule x i t

theorem shifted (x l : Nat) : Evolves (fun t => track x (t+l)) := by
  intro u
  change Back (track x (u+l)) (track x (u+1+l))
  rw [Nat.add_right_comm u 1 l]
  exact run x _

/-- A drop forces ones in both copies at the next tick, from
profile(t+1)+1 through profile(t)−2, inclusive. -/
theorem right_wall (cy : Periodic M.tick x) (bad : steps M.tick x l ≠ x)
    {t i : Nat} (lo : profile x l (t+1) < i) (hi : i+2 ≤ profile x l t) :
    bit x i (t+1) = true ∧ bit x i (t+1+l) = true :=
  SmallMachine1494RightWall.profile_ones (run x) (shifted x l) (peaks cy bad) t i lo hi

/-- The preceding tick and the tick following the block both have
height at most m. No hypothesis is needed on the other ticks. -/
theorem profile_drop (cy : Periodic M.tick x) (bad : steps M.tick x l ≠ x)
    {u k m : Nat} (left : profile x l u ≤ m) (right : profile x l (u+k+1) ≤ m) :
    profile x l (u+k) ≤ m + (2*k+5) :=
  SmallMachine1494RightWall.drop (run x) (shifted x l) (peaks cy bad) left right

theorem band (cy : Periodic M.tick x) (bad : steps M.tick x l ≠ x)
    (pos : 0 < g) (wrap : ∀ t, profile x l (t+g) = profile x l t) (s t : Nat) :
    profile x l s ≤ profile x l t + (g-1)*(g+5) :=
  lap (run x) (shifted x l) (peaks cy bad) pos wrap s t

/-- Any positive return time works, provided the lag itself is not a return. -/
theorem period_band (pos : 0 < p) (ret : steps M.tick x p = x)
    (bad : steps M.tick x l ≠ x) (s t : Nat) :
    profile x l s ≤ profile x l t + (p-1)*(p+5) := by
  refine band ⟨p,pos,ret⟩ bad pos ?_ s t
  intro u
  unfold profile
  rw [Nat.add_comm u p,Nat.add_assoc p u l,steps_add,steps_add,ret]

/-- The shift by g swaps the two inputs to the XOR. -/
theorem half_wrap (ret : steps M.tick x (2*g) = x) (u : Nat) :
    profile x g (u+g) = profile x g u := by
  unfold profile
  rw [show u+g+g = 2*g+u by omega,steps_add M.tick x (2*g),ret,Nat.xor_comm]

/-- At lag g on a cycle of least period 2g, use the shorter lap of g ticks. -/
theorem half_band (least : Least M.tick x (2*g)) (s t : Nat) :
    profile x g s ≤ profile x g t + (g-1)*(g+5) := by
  have pos := least.1
  have bad : steps M.tick x g ≠ x := fun e =>
    Nat.not_le.mpr (by omega) (least.2.2 g (by omega) e)
  exact band ⟨2*g,pos,least.2.1⟩ bad (by omega) (half_wrap least.2.1) s t

/-- Conditional on a genuine 96-cycle. No boundary assumption is needed. -/
theorem period96_band (least : Least M.tick x 96) (s t : Nat) :
    profile x 48 s ≤ profile x 48 t + 2491 :=
  half_band (g := 48) least s t

/-- A verified instance on the period-48 completion D of boundary B. -/
theorem D_band (s t : Nat) : profile D 24 s ≤ profile D 24 t + 667 :=
  half_band (g := 24) D_least s t

/-- The complete profile of D over one half-period. -/
def D_heights : List Nat :=
  [14,10,13,10,20,18,23,20,18,26,24,22,19,17,16,24,22,23,24,22,18,15,13,16]

theorem D_profile : ∀ i : Fin 24, profile D 24 i.val = D_heights[i.val]'i.isLt := by
  decide +kernel

/-- The true spread is 16. Both endpoints occur. -/
theorem D_range : profile D 24 1 = 10 ∧ profile D 24 9 = 26 ∧
    ∀ t, 10 ≤ profile D 24 t ∧ profile D 24 t ≤ 26 := by
  refine ⟨D_profile 1,D_profile 9,?_⟩
  have range : ∀ i : Fin 24, 10 ≤ D_heights[i.val]'i.isLt ∧ D_heights[i.val]'i.isLt ≤ 26 := by
    decide +kernel
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 24
    · rw [D_profile ⟨t,small⟩]
      exact range ⟨t,small⟩
    · rw [show t = t-24+24 by omega,half_wrap (g := 24) D_least.2.1]
      exact ih _ (by omega)

/-- A drop from 14 to 10 forces ones at positions 11 and 12 in both
tick 1 and tick 25. This uses the general theorem on the verified profile. -/
theorem D_wall (i : Nat) (lo : 11 ≤ i) (hi : i ≤ 12) :
    bit D i 1 = true ∧ bit D i 25 = true := by
  have bad : steps M.tick D 24 ≠ D := fun e =>
    Nat.not_le.mpr (by decide) (D_least.2.2 24 (by decide) e)
  have peak : profile D 24 0 = 14 := D_profile 0
  apply right_wall (t := 0) ⟨48, D_least.1, D_least.2.1⟩ bad
  · rw [D_range.1]; exact lo
  · rw [peak]; omega

end SmallMachine1494RightOrbit
