import SmallMachine17169Min
import SmallMachine17169DFA

/-! Generate a candidate for the intersection of a reader with the
preimage of another reader under two ticks of table 17169. -/

namespace SmallMachine17169
open SmallMachineSlow SmallMachineGrowth

abbrev Triple := Nat × List State × Nat

private def follow (a : Rows) (q b : Nat) : Nat :=
  let row := a.getD q (0,0,false)
  if b = 0 then row.1 else row.2.1

private def accept (a : Rows) (q x : Nat) : Bool :=
  if x = 0 then (a.getD q (0,0,false)).2.2
  else accept a (follow a q (x%2)) (x/2)
termination_by x
decreasing_by omega

private def initialTriple (e : Rows) (r : Nat) : Triple :=
  (follow e (follow e 0 (r%2)) (r/2), start 17169 r 2, 0)

private def children (e d : Rows) (q : Nat) (s : Triple) : Triple × Triple × Bool :=
  if q < 3 then
    let r := q-1
    (initialTriple e r, initialTriple e (r+2),
      accept e 0 r && accept d 0 (stack 17169 (start 17169 r 2) 0))
  else
    let (i,u,j) := s
    let move (b : Nat) : Triple :=
      let (v,t) := feed 17169 u b
      (follow e i b, v, follow d j t)
    (move 0, move 1, accept e i 0 && accept d j (stack 17169 u 0))

/-- Breadth-first order, visiting the zero edge first. Slots 0, 1, 2
represent the empty prefix and the two one-bit prefixes. Only later
slots carry triples, each with one of nine two-tick stack states. -/
def productRows (e d : Rows) : Array Triple × Rows := Id.run do
  let mut states : Array Triple := Array.replicate 3 (0,[],0)
  let mut rows : Rows := #[(1,2,accept e 0 0 && accept d 0 0)]
  let mut seen : Std.HashMap Triple Nat := {}
  for q in [1:3 + e.size * d.size * 9] do
    if q == states.size then break
    let (a,b,ok) := children e d q states[q]!
    let i := states.size
    let (left, table) := seen.getThenInsertIfNew? a i
    if left.isNone then states := states.push a
    let j := states.size
    let (right, table) := table.getThenInsertIfNew? b j
    if right.isNone then states := states.push b
    seen := table
    rows := rows.push (left.getD i, right.getD j, ok)
  return (states, rows)

end SmallMachine17169
