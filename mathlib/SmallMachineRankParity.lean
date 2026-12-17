import SmallMachineRankTail
import CollatzDescent
import Mathlib.Data.List.OfFn

/-!
# Finite parity words for the shortcut map

The first symbol is the parity of the seed. Use the residue bijection
to extend a fixed low input block by an arbitrary further parity word.
-/
namespace SmallMachineRank.Entropy
open SmallMachineFiveArithmetic

def parity (x m : ℕ) : List Bool :=
  List.ofFn fun i : Fin m => decide (Nat.repeat (rule false) i.val x % 2 = 1)

@[simp] theorem parity_length (x m : ℕ) : (parity x m).length = m := List.length_ofFn

theorem parity_append (x a b : ℕ) :
    parity x (a+b) = parity x a ++ parity (Nat.repeat (rule false) a x) b := by
  unfold parity
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Fin.val_natAdd,repeat_add]

theorem parity_count (x m : ℕ) : (parity x m).count true = Low.tailOdds x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have one (y : ℕ) : (parity y 1).count true = y % 2 := by
      change [decide (y%2 = 1)].count true = y % 2
      rcases Nat.mod_two_eq_zero_or_one y with h|h <;> rw [h] <;> decide
    rw [parity_append,List.count_append,ih,one,Low.tailOdds]

private theorem iter (x t : ℕ) :
    Nat.repeat (rule false) t x = CollatzDescent.iterate x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have step : rule false x = CollatzDescent.step x := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · rw [rule,CollatzDescent.step,if_pos h,if_pos h]
      rw [CollatzDescent.step,if_neg (by omega),show x = 2*(x/2)+1 by omega,shortcut]
      omega
    rw [CollatzDescent.iterate_succ,← ih,← step,Nat.add_comm t 1,repeat_add]
    rfl

private theorem get_parity (x m i : ℕ) (hi : i < (parity x m).length) :
    (parity x m)[i] = decide (CollatzDescent.iterate x i % 2 = 1) := by
  unfold parity
  rw [List.getElem_ofFn,iter]

theorem parity_iff (x y m : ℕ) :
    parity x m = parity y m ↔ x % 2^m = y % 2^m := by
  constructor
  · intro eq
    apply CollatzDescent.parity_prefix_injective
    intro i hi
    have e : (parity x m)[i]'(by simpa) = (parity y m)[i]'(by simpa) := by simp [eq]
    rw [get_parity,get_parity,decide_eq_decide] at e
    omega
  · intro eq
    have reduce (z i : ℕ) (hi : i < m) :
        CollatzDescent.iterate z i % 2 = CollatzDescent.iterate (z % 2^m) i % 2 := by
      simpa only [Nat.mod_add_div] using
        CollatzDescent.prefix_parity_preserved (z % 2^m) (z / 2^m) m i hi
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hi : i < m := by simpa using h₁
    rw [get_parity,get_parity,reduce x i hi,reduce y i hi,eq]

theorem realize_word (w : List Bool) : ∃ y < 2^w.length, parity y w.length = w := by
  let bit := fun (i : ℕ) => (w[i]?.getD false).toNat
  have bound (i : ℕ) : bit i < 2 := by
    unfold bit
    cases w[i]?.getD false <;> decide
  obtain ⟨y,hy,eq⟩ := CollatzDescent.parity_prefix_realized bit bound w.length
  refine ⟨y,hy,List.ext_getElem (by simp) ?_⟩
  intro i h₁ h₂
  rw [get_parity,eq i h₂]
  simp [bit,List.getElem?_eq_getElem h₂]

theorem realize (x a : ℕ) (hx : x < 2^a) (w : List Bool) :
    ∃ j < 2^w.length, parity (x+2^a*j) (a+w.length) = parity x a ++ w := by
  obtain ⟨y,hy,eq⟩ := realize_word (parity x a ++ w)
  rw [List.length_append,parity_length] at eq hy
  have head := eq
  rw [parity_append] at head
  have low := (parity_iff y x a).mp (List.append_inj_left head (by simp))
  rw [Nat.mod_eq_of_lt hx] at low
  rw [Nat.add_comm a,Nat.pow_add] at hy
  refine ⟨y / 2^a,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hy,?_⟩
  rw [show x+2^a*(y/2^a) = y by rw [← low,Nat.mod_add_div]]
  exact eq

end SmallMachineRank.Entropy
