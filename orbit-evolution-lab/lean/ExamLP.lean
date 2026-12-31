import Std

/-!
A small, untrusted feasibility helper for search programs. This is the
zero-objective dual simplex method, with Bland's rule for ties. At a
dictionary with a negative basic variable all eligible entering columns
tie because the reduced costs are zero. We store exact integer rows and
clear positive denominators. No code here is part of proof replay.
-/

namespace ExamLP

private abbrev Constraint := List (Nat × Int) × Int

/-- den * x[basic] = rhs - dot a x[nonbasic]. -/
private structure Row where
  basic : Nat
  den : Int
  rhs : Int
  a : Array Int
deriving Inhabited

/-- Swap the pivot column and the basic variable. The pivot is negative. -/
private def pivot (r : Row) (j newBasic : Nat) : Row :=
  ⟨newBasic, -r.a[j]!, -r.rhs, (r.a.set! j r.den).map (·.neg)⟩

/-- Substitute p in another row. Skip untouched rows and cancel common factors. -/
private def update (p : Row) (j : Nat) (r : Row) : Row := Id.run do
  let c := r.a[j]!
  if c == 0 then return r
  let den := p.den * r.den
  let rhs := p.den * r.rhs - c * p.rhs
  let a := (r.a.set! j 0).mapIdx fun i v => p.den * v - c * p.a[i]!
  if p.den == 1 then return ⟨r.basic, den, rhs, a⟩
  let mut g := Nat.gcd den.toNat rhs.natAbs
  for v in a do
    if g == 1 then break
    g := Nat.gcd g v.natAbs
  if g == 1 then return ⟨r.basic, den, rhs, a⟩
  let z : Int := g
  return ⟨r.basic, den / z, rhs / z, a.map (· / z)⟩

private def valid (rows : List Constraint) (xs : Array Int) : Bool :=
  rows.all fun (terms, rhs) =>
    decide (terms.foldl (fun s (i, w) => s + w * xs[i]!) 0 ≤ rhs)

/-- Clearing denominators preserves all inequalities with nonpositive RHS.
For mixed RHSs we also try rounding. Check the original inequalities in
every case, including any repeated indices. -/
private def extract (n : Nat) (rows : List Constraint) (table : Array Row) :
    Option (List Int) := Id.run do
  let mut d := 1
  for r in table do
    if r.basic < n then
      d := Nat.lcm d (r.den.toNat / Nat.gcd r.den.toNat r.rhs.natAbs)
  let mut values := Array.replicate n (0 : Int)
  let scale : Int := d
  for r in table do
    if r.basic < n then
      values := values.set! r.basic (scale * r.rhs / r.den)
  if valid rows values then return some values.toList
  for bias in [0, scale / 2, scale - 1] do
    let rounded := values.map fun v => (v+bias)/scale
    if valid rows rounded then return some rounded.toList
  return none

/-- Find a vector of n nonnegative integers for inequalities
`(terms, b)` meaning `Σ (i,w) in terms, w*x[i] ≤ b` with zero-based i.
Repeated indices add. A miss is inconclusive, including invalid indices,
over 256 unknowns, over 1024 rows, the pivot limit, or failed rounding. -/
def solve (n : Nat) (rows : List (List (Nat × Int) × Int)) : Option (List Int) := Id.run do
  if n > 256 || rows.length > 1024 then return none
  let mut table : Array Row := #[]
  for (terms, b) in rows do
    let mut a := Array.replicate n (0 : Int)
    for (i, w) in terms do
      if i >= n then return none
      a := a.modify i (· + w)
    table := table.push ⟨n + table.size, 1, b, a⟩
  let mut cols := Array.range n
  let sentinel := table.size + n
  for _ in [:4096] do
    let mut row := table.size
    let mut best := sentinel
    for i in [:table.size] do
      let r := table[i]!
      if r.rhs < 0 && r.basic < best then
        row := i
        best := r.basic
    if row == table.size then return extract n rows table
    let bad := table[row]!
    let mut col := n
    best := sentinel
    for j in [:n] do
      if bad.a[j]! < 0 && cols[j]! < best then
        col := j
        best := cols[j]!
    if col == n then return none
    let p := pivot bad col best
    cols := cols.set! col bad.basic
    table := table.mapIdx fun i r => if i == row then p else update p col r
  return none

end ExamLP
