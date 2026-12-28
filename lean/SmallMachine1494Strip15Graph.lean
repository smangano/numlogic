import Std

/-!
# Generating and verifying the fifteen-cell graph

Rebuild Claude's subset automaton (`stripd.cpp`) in Lean. Node 0 is
dead and node 1 is initial. A key is a gap clock and a sorted array of
possible strip contents. A packed transition 3*y+a emits letter a and
leaves contents y. Clock 0 is the initial clock, 1+i a distance i mod 3.

The generator is only a search. The checker below separately verifies
coverage for every member of every node, along with the integer weight
inequalities. No correctness property of the hash table, sorting, BFS,
or choice of weights is needed in the soundness proof.
-/

namespace SmallMachine1494.Strip15

abbrev Key := Nat × Array Nat
abbrev Triple := Nat × Nat × Nat

@[inline] def select (r : Triple) (q : Nat) : Nat :=
  if q == 0 then r.1 else if q == 1 then r.2.1 else r.2.2

@[inline] def allowed (c a : Nat) : Bool := a == 0 || c == 0 || c == a+1

@[inline] def tick (c a : Nat) : Nat :=
  if a == 0 then if c == 0 then 0 else c % 3 + 1 else 2

structure Graph where
  nodes : Array Key
  arcs : Array Triple

private structure Work where
  ids : Std.HashMap Key Nat
  nodes : Array Key

private def intern (w : Work) (c a : Nat) (xs : Array Nat) : Work × Nat := Id.run do
  if xs.isEmpty then return (w,0)
  let k := (tick c a, xs.qsort)
  if let some i := w.ids[k]? then return (w,i)
  let i := w.nodes.size
  return (⟨w.ids.insert k i, w.nodes.push k⟩,i)

/-- An incomplete search is harmless. Missing edges fail the independent check. -/
def build (table : Array Triple) (limit : Nat) : Graph := Id.run do
  let root : Key := (0,Array.range table.size)
  let ids : Std.HashMap Key Nat := .emptyWithCapacity limit
  let mut w : Work := ⟨ids.insert root 1, #[(0,#[]),root]⟩
  let mut arcs : Array Triple := #[(0,0,0)]
  let mut seen := Array.replicate (3*table.size) 0
  for i in [1:limit+1] do
    if i >= w.nodes.size then break
    let (c,src) := w.nodes[i]!
    let mut aa := #[]
    let mut bb := #[]
    let mut cc := #[]
    for x in src do
      let r := table[x]!
      for q in [0:3] do
        let z := select r q
        let a := z % 3
        if allowed c a && seen[z]! != i then
          seen := seen.set! z i
          if a == 0 then aa := aa.push (z/3)
          else if a == 1 then bb := bb.push (z/3)
          else cc := cc.push (z/3)
    let (u,a) := intern w c 0 aa
    let (v,b) := intern u c 1 bb
    let (t,d) := intern v c 2 cc
    w := t
    arcs := arcs.push (a,b,d)
  return ⟨w.nodes,arcs⟩

/-- Number of length-L paths, using arbitrary-precision integers. -/
def weights (arcs : Array Triple) (L : Nat) : Array Nat := Id.run do
  let mut w := (Array.replicate arcs.size 1).set! 0 0
  for _ in [0:L] do
    let mut v : Array Nat := .emptyWithCapacity arcs.size
    for (a,b,c) in arcs do
      v := v.push (w[a]! + w[b]! + w[c]!)
    w := v
  return w

/-- Only a successful comparison at a valid position counts as a hit. -/
def find (xs : Array Nat) (y lo hi : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    let j := (lo+hi)/2
    if h : j < xs.size then
      let x := xs[j]
      if x == y then true
      else if x < y then find xs y (j+1) hi fuel
      else find xs y lo j fuel
    else false

structure Cert where
  graph : Graph
  w : Array Nat
  scale : Nat

def generate (table : Array Triple) (limit L : Nat) : Cert :=
  let g := build table limit
  let w := weights g.arcs L
  ⟨g,w,w.foldl min (w[1]!) 1⟩

@[inline] def node (c : Cert) (i : Nat) : Key := c.graph.nodes.getD i (0,#[])
@[inline] def arc (c : Cert) (i a : Nat) : Nat :=
  select (c.graph.arcs.getD i (0,0,0)) a
@[inline] def mass (c : Cert) (i : Nat) : Nat := c.w.getD i 0

@[inline] def checkMove (c : Cert) (i z : Nat) : Bool :=
  let a := z%3
  let d := (node c i).1
  let k := node c (arc c i a)
  !allowed d a || (k.1 == tick d a && find k.2 (z/3) 0 k.2.size 16)

def checkNode (table : Array Triple) (c : Cert) (i : Nat) : Bool :=
  let k := node c i
  10000 * (mass c (arc c i 0) + mass c (arc c i 1) + mass c (arc c i 2)) ≤ 15159 * mass c i &&
    (k.2.isEmpty || c.scale ≤ mass c i) &&
    k.2.all fun x =>
      let r := table.getD x (0,0,0)
      x < table.size && checkMove c i r.1 && checkMove c i r.2.1 && checkMove c i r.2.2

def check (table : Array Triple) (c : Cert) : Bool :=
  let root := node c 1
  c.graph.nodes.size == c.graph.arcs.size && c.graph.nodes.size == c.w.size &&
    mass c 0 == 0 && 0 < c.scale && 100 * mass c 1 ≤ 15565 * c.scale &&
    root.1 == 0 && root.2 == Array.range table.size &&
    (c.graph.nodes.size.all fun i _ => checkNode table c i)

end SmallMachine1494.Strip15
