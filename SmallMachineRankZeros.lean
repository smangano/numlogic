import SmallMachineRankOnes

/-!
# Pumping internal zeros while the first track is padded

In a low-aligned comparison with H·2^w + c, the last q digits below H
are zero provided c < 2^(w-q). When the first word has already ended
there, those columns give a unary scan. Repeating a loop preserves both
the high coefficient H and the positive offset c.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU.EnvelopeLower

theorem width_plus {H w c : Nat} (hH : 0 < H) (small : c < 2^w) :
    width (H*2^w+c) = width H + w := by
  induction w generalizing c with
  | zero => simp [show c = 0 by omega]
  | succ w ih =>
    have := Nat.mul_pos hH (Nat.two_pow_pos (w+1))
    rw [width, if_neg (by omega), Nat.pow_succ, ← Nat.mul_assoc,
        show (H*2^w*2+c)/2 = H*2^w+c/2 by omega]
    rw [Nat.pow_succ] at small
    rw [ih (by omega : c/2 < 2^w)]
    omega

/-- The low w columns of c, including zeros up to the chosen cut. -/
def low_columns (c w : Nat) : List Bool :=
  List.ofFn (fun i : Fin w => c.testBit i)

theorem low_columns_next {c w : Nat} (small : c < 2^w) :
    low_columns c (w+1) = low_columns c w ++ [false] := by
  unfold low_columns
  rw [List.ofFn_succ_last, Fin.val_last, Nat.testBit_lt_two_pow small]
  rfl

theorem bits_plus {H w c : Nat} (hH : 0 < H) (small : c < 2^w) :
    bits (H*2^w+c) = low_columns c w ++ bits H := by
  unfold bits low_columns
  rw [width_plus hH small, Nat.add_comm (width H), List.ofFn_add, Nat.mul_comm H]
  congr 1
  · apply congrArg List.ofFn
    funext i
    rw [Nat.testBit_two_pow_mul_add _ small, Fin.val_castLE, if_pos i.isLt]
  · apply congrArg List.ofFn
    funext i
    rw [Nat.testBit_two_pow_mul_add _ small, Fin.val_natAdd, if_neg (by omega),
        Nat.add_sub_cancel_left]

/-- Extend the gap below H without changing the shorter word or its
comparison with the longer one. Strictness in the size bound prevents
c from setting the first digit in the q-column zero block. -/
theorem pump_zeros {q : Nat} (D : DFA Bool q) {u w c H : Nat}
    (hH : 0 < H) (small : c * 2^q < 2^w) (gap : width u + q ≤ w)
    (acc : D.Accepts (bits u) (H*2^w+c)) (N : Nat) :
    ∃ W : Nat, N ≤ W ∧ D.Accepts (bits u) (H*2^W+c) := by
  let a := w-q
  have ha : a+q = w := by unfold a; omega
  have enough (i : Nat) : c < 2^(a+i) := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a i))
    apply Nat.lt_of_mul_lt_mul_right (a:=2^q)
    rwa [← Nat.pow_add, ha]
  let f := fun i => scan D D.init (bits u) (low_columns c (a+i))
  let g := fun s => D.step s none (some false)
  have shorter (i : Nat) : (bits u).length ≤ (low_columns c (a+i)).length := by
    rw [bits_length, low_columns, List.length_ofFn]
    omega
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [← Nat.add_assoc, low_columns_next (enough i), scan_after_shorter _ _ _ _ _ (shorter i)]
    rfl
  have word (i : Nat) :
      D.Accepts (bits u) (H*2^(a+i)+c) ↔ D.final (scan D (f i) [] (bits H)) := by
    unfold DFA.Accepts f
    rw [bits_plus hH (enough i), scan_after_shorter _ _ _ _ _ (shorter i)]
  obtain ⟨j,_,le,e⟩ := unary_many f g step N
  refine ⟨a+j,by omega,(word j).mpr ?_⟩
  rw [e, ← word q, ha]
  exact acc

end SmallMachineRank
