import SmallMachine1494SymbolicTen
import SmallMachine1494SymbolicLimit

/-!
# A chain reaching the last nonempty level of the nine-tick search

The two-successor search from high row 1 retained a shortest control
word for each first crossing, breaking ties lexicographically in time
order. At level 43 we chose the least row among the shortest words.
Only the witness is needed here. Its 166 bits, earliest in the low
position, actually suffice with seven ticks per crossing.
-/

namespace SmallMachine1494Symbolic

private def choices43 : Nat := 0x200a02c080d1449021600892865126883400018232

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem checked43 :
    replayRecords 7 166 choices43 = some (43, 16044414096395) := by
  decide +kernel

theorem record43_seven : Record 7 43 16044414096395 :=
  replayRecords_sound checked43

theorem record43 : Record 9 43 16044414096395 :=
  record43_seven.mono (by decide)

end SmallMachine1494Symbolic
