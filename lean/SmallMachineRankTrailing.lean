import SmallMachineRankOnes

/-!
# Pumping low ones when words are aligned at the high end

Here each word is individually reversed before the synchronous scan.
Additional columns on the longer word therefore appear at its low end.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU.EnvelopeLower

private theorem append_one {H : Nat} (hH : 0 < H) (w : Nat) :
    bits (H*2^(w+1)-1) = true :: bits (H*2^w-1) := by
  have pos := Nat.mul_pos hH (Nat.two_pow_pos w)
  rw [Nat.pow_succ,← Nat.mul_assoc]
  let x := H*2^w*2-1
  have div : x/2 = H*2^w-1 := by unfold x; omega
  have on : x.testBit 0 = true := by rw [Nat.testBit_zero]; unfold x; simp; omega
  change bits x = true :: _
  unfold bits
  rw [width,if_neg (by unfold x; omega),div,List.ofFn_succ]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change x.testBit i.val.succ = _
    rw [Nat.testBit_succ,div]

private theorem width_append {H : Nat} (hH : 0 < H) (a i : Nat) :
    width (H*2^(a+i)-1) = width (H*2^a-1) + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,← bits_length,append_one hH,List.length_cons,bits_length,ih,
        Nat.add_assoc]

/-- Pump the last q trailing ones while holding the most significant
end of each word fixed. The enlarged word has the same high factor H. -/
theorem pump_trailing {q : Nat} (D : DFA Bool q) {u w H : Nat}
    (hH : 0 < H) (long : q ≤ w) (gap : width u + q ≤ width (H*2^w-1))
    (acc : D.final (scan D D.init (bits u).reverse (bits (H*2^w-1)).reverse))
    (N : Nat) :
    ∃ W : Nat, N ≤ W ∧ D.final (scan D D.init (bits u).reverse (bits (H*2^W-1)).reverse) := by
  let a := w-q
  have ha : a+q = w := Nat.sub_add_cancel long
  have before : width u ≤ width (H*2^a-1) := by
    have eq := width_append hH a q
    rw [ha] at eq
    omega
  let f := fun i => scan D D.init (bits u).reverse (bits (H*2^(a+i)-1)).reverse
  let g := fun s => D.step s none (some true)
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [← Nat.add_assoc,append_one hH,List.reverse_cons,scan_after_shorter]
    · rfl
    rw [List.length_reverse,List.length_reverse,bits_length,bits_length,width_append hH]
    omega
  obtain ⟨j,_,le,e⟩ := unary_many f g step N
  refine ⟨a+j,by omega,?_⟩
  change D.final (f j)
  rw [e]
  unfold f
  rw [ha]
  exact acc

end SmallMachineRank
