import RecordOneData
import OELGroupingGuardPrices

/-!
# Record 1 holds from 49 bits onward

The generated lists are data only. The kernel checks the initial partition
and all three incoming states for every prefix in every layer.
-/

namespace Guarded1494
open SmallMachineRegular (width)
open OELGrouping (trace)

theorem startsOne : Prefix.initial 8 cover = true := by decide +kernel

theorem layersOne : Prefix.valid recordOne cover = true := by decide +kernel

theorem excludeOne (x t : Nat) (hx : 49 ≤ width x) : trace 1494 x t ≠ recordOne :=
  Prefix.excludes startsOne layersOne x t hx

/-- The starting restriction cannot be omitted. This is the same real
trace checked in the audit's WidthExample.lean. -/
theorem narrowOne : width 0x742ef3 = 23 ∧ trace 1494 0x742ef3 40 = recordOne :=
  by decide +kernel

#print axioms excludeOne
#print axioms narrowOne
end Guarded1494
