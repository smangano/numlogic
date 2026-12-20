import SmallMachine17169Table

/-! The kernel has checked each row. Check the start and apply the simulation. -/
namespace SmallMachine17169
open Cascade

theorem layers_checked : allLayers :=
  Table.sound (t := witness) (by decide +kernel) rows_checked.valid

end SmallMachine17169
