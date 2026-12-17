import SmallMachineRankOptimal

/-!
# Binary entropy at the weight for a longer horizon
The rate below is a lower bound obtained from a family of parity words.
It does not assume that the true survival exponent has a limit.
-/

namespace SmallMachineRank.Entropy

noncomputable def rate (c : ℝ) : ℝ :=
  -(((1+c)*freq) * Real.log ((1+c)*freq) +
    (1-(1+c)*freq)*Real.log (1-(1+c)*freq)) / Real.log 2

@[simp] theorem rate_zero : rate 0 = exponent := by
  simp [rate, exponent, entropy]

end SmallMachineRank.Entropy
