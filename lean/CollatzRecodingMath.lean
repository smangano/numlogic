import Std

/-! Arithmetic shared by the specialized and general recoding bounds. -/

namespace BooleanMachine

/-- An odd slope permutes the h-bit words. Choose the low bit, then
solve the remaining problem after removing it. -/
theorem recoding_onto (h a : Nat) (odd : a % 2 = 1) (b x : Nat) :
    ∃ z < 2^h, (b+a*z) % 2^h = x % 2^h := by
  induction h generalizing b x with
  | zero => exact ⟨0, by decide, by simp [Nat.mod_one]⟩
  | succ h ih =>
    let t := if b%2 = x%2 then 0 else 1
    have low : (b+a*t)%2 = x%2 := by
      unfold t
      split <;> simp_all only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] <;> omega
    obtain ⟨z, hz, e⟩ := ih ((b+a*t)/2) (x/2)
    refine ⟨t+2*z, by rw [Nat.pow_succ']; unfold t; split <;> omega, ?_⟩
    rw [Nat.mul_add, Nat.mul_left_comm a 2, ← Nat.add_assoc, Nat.pow_succ',
      Nat.mod_mul, Nat.mod_mul (x := x), Nat.add_mul_mod_self_left, low,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), e]

/-- An injection between finite index sets bounds their sizes. -/
theorem fin_le {a b : Nat} (f : Fin a → Fin b) (inj : Function.Injective f) :
    a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    let v := f (Fin.last a)
    have avoid (i : Fin a) : (f i.castSucc).val ≠ v.val := by
      intro eq
      have clash := congrArg Fin.val (inj (show f i.castSucc = f (Fin.last a) from Fin.ext eq))
      simp only [Fin.val_castSucc, Fin.val_last] at clash
      omega
    let g (i : Fin a) : Fin (b-1) :=
      ⟨if (f i.castSucc).val < v.val then (f i.castSucc).val else (f i.castSucc).val-1,
       by have := avoid i; split <;> omega⟩
    have one : Function.Injective g := by
      intro i j e
      have same := congrArg Fin.val e
      dsimp only [g] at same
      have ai := avoid i
      have aj := avoid j
      have eq : f i.castSucc = f j.castSucc := by
        apply Fin.ext
        split at same <;> split at same <;> omega
      exact Fin.ext (congrArg (@Fin.val (a+1)) (inj eq))
    have := ih g one
    have := v.isLt
    omega

end BooleanMachine
