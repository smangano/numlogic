import Std

/-! Candidate DFA quotients. The caller checks the returned map independently. -/

namespace SmallMachine17169

abbrev Rows := Array (Nat × Nat × Bool)

/-- Refine the partition of a binary DFA with in-range successors. The first
pass sees only final flags. Numbering classes by first occurrence keeps
state zero at zero, and makes the labels stable when the count stabilizes. -/
def minimize (a : Rows) : Rows × Array Nat := Id.run do
  let mut classes := Array.replicate a.size 0
  let mut rows : Rows := #[]
  for _ in [:a.size + 1] do
    let count := rows.size
    rows := .emptyWithCapacity count
    let mut ids := Array.emptyWithCapacity a.size
    let mut seen : Std.HashMap Nat Nat := .emptyWithCapacity count
    for (q₀, q₁, final) in a do
      let i := classes[q₀]!
      let j := classes[q₁]!
      -- Both successor labels are below count after the initial pass.
      let key := (i * count + j) * 2 + final.toNat
      let (hit, table) := seen.getThenInsertIfNew? key rows.size
      seen := table
      ids := ids.push (hit.getD rows.size)
      if hit.isNone then rows := rows.push (i, j, final)
    classes := ids
    if count == rows.size then break
  return (rows, classes)

end SmallMachine17169
