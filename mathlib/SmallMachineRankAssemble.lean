import SmallMachineRankRight
import SmallMachineRankWindows
import SmallMachineRankShiftCount
import SmallMachineRankChoose
import SmallMachineRankGain

/-!
# From prescribed parity words to many failures

The guard fixes the lowest a digits. The next m digits realize a
chosen parity continuation. A successful window choice then supplies
the next L digits. Finally the guard supplies a bounded correction.
These operations preserve the earlier choices because each one changes
only digits above the part already fixed.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic Low

private def Corrections (R : Rel) (u : List Bool) (q B a X : ℕ) : Prop :=
  ∀ v : List Bool, ∃ b : List Bool, b.length ≤ B ∧ b.getLast? = some true ∧
    let x := X + 2^a * (value v + 2^v.length * value b)
    0 < x ∧ width x = a + v.length + b.length ∧
    ∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬R x y

private theorem digit_bound {a m X k : ℕ} (hx : X < 2^a) (hk : k < 2^m) :
    X + 2^a*k < 2^(a+m) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (show X + 2^a*k < 2^a*(k+1) by rw [Nat.mul_succ]; omega)
    (Nat.mul_le_mul_left _ hk)

private theorem append_high (x N h : ℕ) :
    parity (x + 2^N*h) N = parity x N := by
  apply (parity_iff _ _ _).mpr
  simp

/-- Complete the two free blocks before adding the bounded correction.
The window condition handles all possible values of that correction. -/
private theorem complete_seed {q B N L a m X k t₀ : ℕ} {R : Rel} {u w : List Bool}
    (correct : Corrections R u q B a X)
    (am : a+m = N) (hx : X < 2^a) (hk : k < 2^m)
    (par : parity (X + 2^a*k) N = parity X a ++ w)
    (windows : Windows u q N L B t₀)
    (growth : ∀ h t : ℕ, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
      2^(t+min L (t/4)) ≤ 3^tailOdds (X + 2^a*k + 2^N*h) t) :
    ∃ x : ℕ, N+L ≤ width x ∧ width x ≤ N+L+B ∧ (parity x N).drop a = w ∧
      (∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬ R x y) ∧
      ∀ t, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
        Guard.Padded u q (width x) (bits (Nat.repeat (rule false) t x)) := by
  obtain ⟨j,hj,mark⟩ := windows _ (by rw [← am]; exact digit_bound hx hk) growth
  obtain ⟨p,lp,vp⟩ := word_value hk
  obtain ⟨s,ls,vs⟩ := word_value hj
  obtain ⟨b,lb,_,_,len,exclude⟩ := correct (p ++ s)
  let x := X + 2^a*(value (p ++ s) + 2^(p ++ s).length * value b)
  let h := j + 2^L * value b
  have high : h < 2^(L+B) :=
    digit_bound hj (Nat.lt_of_lt_of_le (value_bound b) (Nat.pow_le_pow_right (by decide) lb))
  have low : h % 2^L = j := by simp [h,Nat.mod_eq_of_lt hj]
  have eq : x = X + 2^a*k + 2^N*h := by
    unfold x h
    rw [value_append,lp,vp,vs,List.length_append,lp,ls,
        ← am,Nat.pow_add 2 a m,Nat.pow_add 2 m L,Nat.add_assoc k,
        Nat.mul_assoc (2^m),← Nat.mul_add,Nat.mul_add (2^a) k,
        ← Nat.mul_assoc,← Nat.add_assoc]
  change width x = _ at len
  rw [List.length_append,lp,ls] at len
  have upper : width x ≤ N+L+B := by omega
  refine ⟨x,by omega,upper,?_,exclude,?_⟩
  · rw [eq,append_high,par,List.drop_append,parity_length,Nat.sub_self,
        List.drop_eq_nil_of_le (by simp),List.nil_append,List.drop_zero]
  intro t lo hi
  obtain ⟨v,z,e,gap⟩ := mark h high low t lo hi
  refine ⟨v,z,?_,upper.trans gap⟩
  rwa [eq]

/-- Conditional only on the window estimate. The guard and correction
bound are fixed before the scales are chosen. Each ballot word can
use its own successful choice of high digits. -/
theorem assemble {q : ℕ} (D : DFA Bool q) {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) (tr : Trans R) (cut : ℕ) :
    ∃ (u : List Bool) (B : ℕ), u.getLast? = some true ∧ u.length ≤ B ∧ ∀ N L t₀ W : ℕ,
      32*(B+1) ≤ t₀ → W = 16*(L+B+t₀+1) → W+2*B < N →
      width cut+t₀ ≤ N → Windows u q N L B t₀ →
      ∃ m n : ℕ, m+W ≤ N ∧ N ≤ m+W+2*B ∧
        N+L ≤ n+t₀ ∧ n ≤ N+L+B+t₀ ∧
        m.choose (threshold m) ≤ m*((B+2*t₀+1)*t₀*(failures R cut n).card) := by
  obtain ⟨u,last,B,hu,family⟩ := right_family D ok wf
  refine ⟨u,B,last,hu,?_⟩
  intro N L t₀ W early scale room big windows
  obtain ⟨V,c,h,lo,hi,hc,small,_,hh,hit,_,hx,correct⟩ := family W
  let a := V + u.length
  let X := (value u + 1)*2^V - c
  let m := N-a
  have am : a+m = N := by unfold m a; omega
  have start : t₀ ≤ a := by unfold a; omega
  have positive : 0 < m := by unfold m a; omega
  obtain ⟨S,count,good⟩ := ballot m (threshold m) positive (threshold_le m) (threshold_pow m)
  have witness : ∀ w ∈ S, ∃ x : ℕ, N+L ≤ width x ∧ width x ≤ N+L+B ∧
      (parity x N).drop a = w ∧
      (∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬ R x y) ∧
      ∀ t, t₀ ≤ t → t ≤ N+L+B+2*t₀ →
        Guard.Padded u q (width x) (bits (Nat.repeat (rule false) t x)) := by
    intro w hw
    obtain ⟨len,_,rise⟩ := good w hw
    obtain ⟨k,hk,par⟩ := realize X a hx w
    rw [len] at hk
    rw [len,am] at par
    apply complete_seed (k:=k) correct am hx hk par windows
    intro j t low high
    have extended : parity (X + 2^a*k + 2^N*j) N = parity X a ++ w := by
      rw [append_high,par]
    exact gain (u:=u) (V:=V) rfl rfl hit hh hu hc small (by omega) extended
      (by rwa [len]) early (by omega) low high
  obtain ⟨n,lower,upper,survive⟩ := shift_count tr u S (by omega) start
    (by omega : width cut+t₀ ≤ N+L) am witness
  refine ⟨m,n,?_,?_,lower,upper,count.trans (Nat.mul_le_mul_left _ survive)⟩ <;>
    unfold a at am <;> omega

end SmallMachineRank.Entropy
