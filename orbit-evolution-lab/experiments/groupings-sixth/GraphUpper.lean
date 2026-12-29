import SixthTree

/-! A certificate for the entire literal-move graph. No orbit exclusions
are assumed here. Applying it to the scanner separately requires them. -/
namespace Sixth1494
open OELGrouping.Exclusions

theorem validSixth : IndexedPrices.valid forbidden table 1 (-2) 1 6 41 = true := by
  decide +kernel

theorem upper : Checked moves forbidden 1 6 41 (IndexedPrices.price validSixth) :=
  IndexedPrices.checked validSixth

#print axioms validSixth
#print axioms upper
end Sixth1494
