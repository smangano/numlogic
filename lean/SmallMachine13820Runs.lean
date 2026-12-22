import SmallMachine13820

/-!
# Counter rules for table 13820

M is a word of ones. W and D insert one and two zeros respectively.
All lengths are read from the low end. We allow any final length,
even zero. The equations apply to the actual integer transition.
-/

namespace SmallMachine13820
open SmallMachineSlow

private theorem endB (c : Nat) : scan 13820 1 (M c) = M (c+1) := by
  have h : turn 1 c = 1 := by unfold turn; split <;> rfl
  rw [M, scan_ones, h, finish.2.1, M]
  exact ones_snoc c 0

private theorem endC_even {c : Nat} (hc : c%2 = 0) :
    scan 13820 2 (M c) = M c := by
  rw [M, scan_ones, turn, if_pos hc, finish.2.2]

private theorem endC_odd {c : Nat} (hc : c%2 = 1) :
    scan 13820 2 (M c) = W c 1 := by
  rw [M, scan_ones, turn, if_neg (by omega), show next 13820 2 1 = 0 by decide, finish.1]
  rfl

private theorem lead {a : Nat} (x : Nat) :
    tick 13820 (ones (a+1) x) = ones a (scan 13820 (turn 0 (a+1)) x) := by
  rw [tick, scan_ones, ones]; omega

theorem M_even {a : Nat} (ha : (a+1)%2 = 0) :
    tick 13820 (M (a+1)) = W a 1 := by
  rw [M, lead, turn, if_pos ha, finish.1]; rfl

theorem M_odd {a : Nat} (ha : (a+1)%2 = 1) :
    tick 13820 (M (a+1)) = M a := by
  rw [M, lead, turn, if_neg (by omega), show next 13820 0 1 = 2 by decide, finish.2.2]
  rfl

theorem W_end (c : Nat) : tick 13820 (W 0 c) = M (c+1) := by
  rw [tick, W, ones, zeroA, endB]; omega

theorem W_even {a : Nat} (ha : (a+1)%2 = 0) (c : Nat) :
    tick 13820 (W (a+1) c) = W a (c+1) := by
  rw [W, lead, turn, if_pos ha, zeroA, endB]; rfl

theorem W_odd_even {a c : Nat} (ha : (a+1)%2 = 1) (hc : c%2 = 0) :
    tick 13820 (W (a+1) c) = W a c := by
  rw [W, lead, turn, if_neg (by omega), show next 13820 0 1 = 2 by decide,
    zeroC, endC_even hc]; rfl

theorem W_odd_odd {a c : Nat} (ha : (a+1)%2 = 1) (hc : c%2 = 1) :
    tick 13820 (W (a+1) c) = D a c 1 := by
  rw [W, lead, turn, if_neg (by omega), show next 13820 0 1 = 2 by decide,
    zeroC, endC_odd hc]; rfl

theorem D_odd {a b : Nat} (ha : (a+1)%2 = 1) (hb : b%2 = 1) (c : Nat) :
    tick 13820 (D (a+1) b c) = D a b (c+1) := by
  rw [D, lead, turn, if_neg (by omega), show next 13820 0 1 = 2 by decide,
    zeroC, W, scan_ones, turn, if_neg (by omega), show next 13820 2 1 = 0 by decide,
    zeroA, endB]; rfl

theorem D_even_even {a c : Nat} (ha : (a+1)%2 = 0) (b : Nat) (hc : c%2 = 0) :
    tick 13820 (D (a+1) b c) = W a (b+1+c) := by
  rw [D, lead, turn, if_pos ha, W, replace_second, endC_even hc, W, M, M,
    ones_add (b+1) c]

theorem D_even_odd {a c : Nat} (ha : (a+1)%2 = 0) (b : Nat) (hc : c%2 = 1) :
    tick 13820 (D (a+1) b c) = D a (b+1+c) 1 := by
  rw [D, lead, turn, if_pos ha, W, replace_second, endC_odd hc, D, W, W,
    ones_add (b+1) c]

theorem D_end_even (b : Nat) {c : Nat} (hc : c%2 = 0) :
    tick 13820 (D 0 b c) = M (b+1+c) := by
  rw [tick, D, ones, W, replace_second, endC_even hc, M, M, ones_add (b+1) c]; omega

theorem D_end_odd (b : Nat) {c : Nat} (hc : c%2 = 1) :
    tick 13820 (D 0 b c) = W (b+1+c) 1 := by
  rw [tick, D, ones, W, replace_second, endC_odd hc, W, W, ones_add (b+1) c]; omega

end SmallMachine13820
