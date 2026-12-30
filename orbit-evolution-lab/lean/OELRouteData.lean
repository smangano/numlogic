import Lean.Elab.Term

/-!
A fast producer of candidate orbit traces for D2.11. Its only output to the
proof is a natural number literal. The kernel independently checks the
packed trace, including the endpoints, before a first-hit lemma can use it.
-/
namespace OELRouteData

-- One table entry consumes twelve input bits, retaining all twelve emissions.
private def blocks : Array (Nat × Nat) := Id.run do
  let mut tab := #[]
  for i in [:3*4096] do
    let mut q := i / 4096
    let mut out := 0
    for b in [:12] do
      let d := 14031 / 6^(2*q + ((i >>> b) % 2)) % 6
      q := d / 2
      out := out ||| ((d%2) <<< b)
    tab := tab.push (q, out)
  return tab

private def tick (x : Nat) : Nat := Id.run do
  let mut q := 0
  let mut y := 0
  let mut shift := 0
  let mut n := x
  while n != 0 do
    let (state, digit) := blocks[4096*q + n%4096]!
    y := y ||| (digit <<< shift)
    n := n >>> 12
    q := state
    shift := shift + 12
  return (y ||| (blocks[4096*q]!.2 <<< shift)) >>> 1

-- Balanced concatenation keeps the size of intermediate literals small.
private partial def pack (x t : Nat) : Nat × Nat :=
  if t == 0 then (0, x)
  else if t == 1 then (x, tick x)
  else
    let half := t / 2
    let (lo, y) := pack x half
    let (hi, z) := pack y (t - half)
    (lo ||| (hi <<< (432*half)), z)

elab "trace14031(" h:num "," d:num "," t:num ")" : term => do
  return Lean.mkRawNatLit (pack (h.getNat <<< d.getNat) t.getNat).1

end OELRouteData
