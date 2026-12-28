import JointReaders

/-! Witness producer for the first batch in increasing width.
Only a verified cycle is conclusive. The proof does not import this file. -/

open Joint1494 SmallMachineSlow
open SmallMachineRegular (width)

abbrev Graph := Std.HashMap Label (List (Label × Nat))

/-- Return the concrete edge witnesses for a path in the current graph.
An empty path allows a new self-loop to be detected as well. -/
def path (g : Graph) (start goal : Label) : Option (List Nat) := Id.run do
  let mut seen := ({} : Std.HashSet Label).insert start
  let mut queue : Array (Label × List Nat) := #[(start, [])]
  for i in [:g.size + 1] do
    let some (v, rev) := queue[i]? | break
    if v == goal then return some rev.reverse
    for (dest, x) in g.getD v [] do
      if dest == goal then return some (x :: rev).reverse
      if g.contains dest && !seen.contains dest then
        seen := seen.insert dest
        queue := queue.push (dest, x :: rev)
  return none

def main : IO UInt32 := do
  let mut g : Graph := {}
  let mut edges := 0
  for x in [:4096] do
    let y := tick 1494 x
    let m := (width y : Int) - width x
    let s := vertex x
    let t := vertex y
    let outgoing := g.getD s []
    if decide (Tight s t m) && !outgoing.any (fun e => e.1 == t) then
      edges := edges + 1
      if let some back := path g t s then
        IO.println s!"Stop at x={x} after {x+1} inputs and {edges} distinct tight edges."
        for u in x :: back do
          let v := tick 1494 u
          IO.println s!"{u} -> {v}, gain {OELGrouping.gain 1494 u}, {repr (vertex u)} -> {repr (vertex v)}"
        return 0
      g := g.insert s ((t,x) :: outgoing)
  IO.eprintln "Inconclusive first batch. No inference about larger widths."
  return 2
