import SmallMachineRankTail
import SmallMachineRankGuard

/-! A uniform choice of L extra bits with arbitrary bounded high corrections. -/
namespace SmallMachineRank.Entropy
open SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic Low

def Windows (u : List Bool) (q N L B t₀ : Nat) : Prop :=
  ∀ x : Nat, x < 2^N →
    (∀ h t : Nat, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
      2^(t+min L (t/4)) ≤ 3^tailOdds (x + 2^N*h) t) →
    ∃ j < 2^L, ∀ h : Nat, h < 2^(L+B) → h % 2^L = j →
    ∀ t, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
      Guard.Padded u q (N+L+B) (bits (Nat.repeat (rule false) t (x + 2^N*h)))

theorem word_value {x n : Nat} (lt : x < 2^n) :
    ∃ w : List Bool, w.length = n ∧ value w = x := by
  have h := value_bits (1*2^n+x)
  rw [bits_plus (by decide) lt,value_append,value_bits] at h
  have len : (low_columns x n).length = n := by simp [low_columns]
  rw [len,Nat.mul_one,Nat.one_mul] at h
  exact ⟨_,len,by omega⟩

end SmallMachineRank.Entropy
