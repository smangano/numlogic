import Std

/-!
# Charging stretches separately across an arbitrary number of moves

Each (s,l) describes l consecutive cells with entering exponent s.
The grouping, conservation identities and estimates on group lengths
are hypotheses here. See paper/switch-two-state.md for the derivation.
-/
namespace SmallMachineSilentCharge

def cells (gs : List (Nat × Nat)) := (gs.map Prod.snd).sum
def mass (gs : List (Nat × Nat)) := (gs.map fun p => p.1*p.2).sum

/-- The enumerator need only check exponents below 22. -/
def allowed (p : Nat × Nat) : Prop := (22-p.1)*p.2 ≤ 204

theorem charge (gs : List (Nat × Nat)) (valid : ∀ p ∈ gs, allowed p) :
    22*cells gs ≤ mass gs + 204*gs.length := by
  induction gs with
  | nil => simp [mass,cells]
  | cons p gs ih =>
    have h := valid p (by simp)
    have i := ih (fun q hq => valid q (by simp [hq]))
    unfold allowed at h
    rw [Nat.sub_mul] at h
    simp only [cells,mass,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at i ⊢
    omega

/-- d rows, w columns after the compulsory prefix, C total odd ticks. -/
theorem bound (gs : List (Nat × Nat)) (d w C : Nat)
    (valid : ∀ p ∈ gs, allowed p)
    (size : cells gs = w*d) (conserve : mass gs = w*C)
    (groups : gs.length+3*d ≤ 2*C) :
    22*(w*d)+612*d ≤ w*C+408*C := by
  have h := charge gs valid
  rw [size,conserve] at h
  omega

theorem ten (gs : List (Nat × Nat)) (d w C : Nat) (pos : 0<d) (large : 290≤w)
    (valid : ∀ p ∈ gs, allowed p)
    (size : cells gs = w*d) (conserve : mass gs = w*C)
    (groups : gs.length+3*d ≤ 2*C) :
    10*d < C := by
  have h := bound gs d w C valid size conserve groups
  apply Nat.lt_of_not_ge
  intro low
  have h1 := Nat.mul_le_mul_left w low
  rw [Nat.mul_left_comm] at h1
  have h2 := Nat.mul_le_mul_right d large
  omega

end SmallMachineSilentCharge
