/- Submitted search program for Claude's single-tick rule (4485c6d7).
   Build the inequalities from the six rows. No machine number, precomputed
   reader or stored price enters this program. ExamLP is a generic helper. -/
private abbrev Term := Nat × Int
private abbrev Row := List Term × Int

-- Name states in order of discovery, starting at zero.
private def readers : List (List Nat) := Id.run do
  let mut shapes := []
  for n in [1:4] do
    let mut partials := [([], 1)]
    for _ in [:2*n] do
      partials := partials.flatMap fun (ds,seen) =>
        if ds.length ≥ 2*seen then [] else
          (List.range (min n (seen+1))).map fun j => (ds ++ [j], max seen (j+1))
    for (ds,seen) in partials do
      if seen == n then shapes := (ds ++ List.replicate (6-2*n) 0) :: shapes
  return shapes.reverse

private def fit (rows : List (List Nat)) (dest : List Nat) :
    Option (List (List Int)) := Id.run do
  let spare := 0
  let col := fun (q b k : Nat) => ((rows[2*q+b]?.getD [])[k]?.getD 0)
  let D := fun (a b : Nat) => dest[2*a+b]?.getD 0
  -- Variables W (0..5), E (6..8), K (9..35). K is unshifted here.
  let w := fun (a b : Nat) => 2*a+b
  let e := fun (a : Nat) => 6+a
  let key := fun (q a t : Nat) => q + 3*a + 9*t
  let succ := fun (i b : Nat) =>
    key (col (i%3) b 0) (D (i/3%3) b) (D (i/9) (col (i%3) b 1))
  let mut constraints : List Row := (List.range 6).map fun j => ([(j,-1)], -1)
  for t in [:3] do
    constraints := ([(e t,1),(w t 0,-1),(e (D t 0),-1)],0) :: constraints
  let mut active := []
  for b in [:2] do
    let i := key (col 0 b 0) (D 0 b) 0
    constraints := ([(9+i,1),(w 0 b,-1)],0) :: constraints
    if !active.contains i then active := i :: active
  -- Only reachable triples need a credit. At most 27 can be discovered.
  for j in [:27] do
    if j ≥ active.length then break
    let i := active[j]?.getD 0
    let q := i%3
    let a := i/3%3
    let t := i/9
    let x := col q 0 1
    let y := col (col q 0 0) 0 1
    let flush : List Term :=
      if y == 1 then [(w t x,1),(w (D t x) 1,1),(e (D (D t x) 1),1)]
      else if x == 1 then [(w t 1,1),(e (D t 1),1)]
      else [(e t,1)]
    constraints := ((9+i,-1) :: (e a,-1) :: flush,0) :: constraints
    for b in [:2] do
      let k := succ i b
      if !active.contains k then active := active ++ [k]
      constraints := ([(9+k,1),(w t (col q b 1),1),(9+i,-1),(w a b,-1)],0) :: constraints
  let some ans := ExamLP.solve 36 constraints | return none
  let credits := (List.range 27).map fun i =>
    if active.contains i then (ans[9+i]?.getD 0) + 1 else 0
  return some [dest.map Int.ofNat, (ans.take 6).map (· - 1), (ans.drop 6).take 3, credits]

def search (rows : List (List Nat)) : Option (List (List Int)) := Id.run do
  for ds in readers do
    if let some d := fit rows ds then return some d
  return none
