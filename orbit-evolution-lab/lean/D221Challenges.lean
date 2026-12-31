import D221Selected

/-! The first window counterexamples in the D2.21 record happen to have
    zero counter throughout. Checking those concrete starts suffices for
    both tests, including all nine proposed coefficients. -/
namespace D221
open SmallMachineSlow D220

def value (r : Reader) (a x i : Nat) : Nat :=
  let y := run D216.code x i
  score r y + a * countBits y

def Breaks (r : Reader) (x j : Nat) : Prop :=
  onBlock x ∧ countBits (run D216.code x j) = 0 ∧
    ∀ i : Fin j, countBits (run D216.code x i.val) = 0 ∧
      score r (run D216.code x i.val) < score r (run D216.code x j)

instance (r : Reader) (x j : Nat) : Decidable (Breaks r x j) := by
  unfold Breaks onBlock
  infer_instance

def witness (pad : Bool) (i : Fin 8) : Nat :=
  if pad then [1,1,6,10,61,58,58,349][i.val]'i.isLt
  else [2,1,13,10,62,61,58,446][i.val]'i.isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private theorem cases_checked : ∀ pad : Bool, ∀ i : Fin 8,
    Breaks (if pad then padded else finite) (witness pad i) (i.val+1) := by
  decide +kernel

/-- At each tested stride a new strict record defeats both the comparison
to the initial price and comparison to all previous prices. -/
theorem broken (pad : Bool) (j a : Nat) (pos : 1 ≤ j) (lim : j ≤ 8) :
    ∃ x, onBlock x ∧ ∀ t, t < j →
      value (if pad then padded else finite) a x t <
      value (if pad then padded else finite) a x j := by
  let i : Fin 8 := ⟨j-1, by omega⟩
  have h := cases_checked pad i
  rw [show i.val+1 = j by change j-1+1=j; omega] at h
  refine ⟨witness pad i, h.1, fun t lt => ?_⟩
  obtain ⟨z,gt⟩ := h.2.2 ⟨t,lt⟩
  unfold value
  simp only [z, h.2.1, Nat.mul_zero, Nat.add_zero]
  exact gt

end D221
