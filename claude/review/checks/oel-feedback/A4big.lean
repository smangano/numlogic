def paFlush (a : Array Nat) (q : Nat) : Nat :=
  let u := a[2*q]!
  u % 2 + 2 * (a[2*(u/2)]! % 2)

def paTick (a : Array Nat) (x : Nat) : Nat := Id.run do
  let mut y := x
  let mut q := 0
  let mut z := 0
  let mut w := 1
  for _ in [:64] do
    if y == 0 then break
    let u := a[2*q + y%2]!
    z := z + w * (u%2)
    w := 2*w
    q := u/2
    y := y/2
  return (z + w * paFlush a q)/2

def paInsert (g : Array (Bool × List Nat)) (t e : Nat) : Array (Bool × List Nat) :=
  let v := g[t]!
  if v.2.contains e then g else g.set! t (v.1, e :: v.2)

def paStart : Array (Bool × List Nat) := Id.run do
  let mut g : Array (Bool × List Nat) := #[(false, []), (true, []), (false, [])]
  for i in [:2] do
    for j in [:2] do
      let e := 4*(j+1) + 2*i + j
      g := paInsert g 0 e
      g := paInsert g (i+1) e
  return g

def paTrans (a : Array Nat) (n k e : Nat) : Nat :=
  let u := a[2*(k/3) + (e/2)%2]!
  let v := a[2*(k%3) + e%2]!
  4*(n + 9*(e/4) + 3*(u/2) + v/2) + 2*(u%2) + v%2

def paImage (a : Array Nat) (g : Array (Bool × List Nat)) :
    Array (Bool × List Nat) × Array Nat × List Nat := Id.run do
  let n := g.size
  let mut h := g ++ Array.replicate (9*n) (false, [])
  let mut seen := Array.replicate (10*n) false
  let mut ids : Array Nat := #[]
  let mut roots : List Nat := []
  for e in g[0]!.2 do
    let q := paTrans a n 0 e / 4
    if !seen[q]! then
      seen := seen.set! q true
      ids := ids.push q
      roots := q :: roots
  for i in [:9*n] do
    if i >= ids.size then break
    let q := ids[i]!
    let s := (q-n)/9
    let k := (q-n)%9
    let fin := g[s]!.1 && (paFlush a (k/3) == 0) && (paFlush a (k%3) == 0)
    let mut outs : List Nat := []
    for e in g[s]!.2 do
      let z := paTrans a n k e
      if !(outs.contains z) then outs := z :: outs
      let b := z/4
      if !seen[b]! then
        seen := seen.set! b true
        ids := ids.push b
    h := h.set! q (fin, outs)
  return (h, ids, roots)

def paBounds (h : Array (Bool × List Nat)) : Option (Array Nat) := Id.run do
  let mut b := Array.replicate h.size 0
  for _ in [:min 65 (h.size+1)] do
    let mut changed := false
    for t in [:h.size] do
      let mut v := b[t]!
      for e in h[t]!.2 do
        if e%2 == 0 then
          v := max v (2*b[e/4]! + (e/2)%2)
      if v >= (2:Nat)^62 then return none
      if v != b[t]! then
        changed := true
        b := b.set! t v
    if !changed then return some b
  return none

def paSim (n : Nat) (h : Array (Bool × List Nat)) (ids : Array Nat) :
    Array Nat × Array Nat := Id.run do
  let mut dest : Array Nat := Array.replicate (4*n) 0
  let mut ends : Nat := 1
  for t in [:n] do
    if h[t]!.1 then ends := ends ||| ((1:Nat) <<< t)
    for e in h[t]!.2 do
      let i := 4*t + e%4
      dest := dest.set! i (dest[i]! ||| ((1:Nat) <<< (e/4)))
  let full := ((1:Nat) <<< n) - 1
  let mut can : Array Nat := Array.replicate h.size 0
  for q in ids do
    can := can.set! q (if h[q]!.1 then ends else full)
  for _ in [:n*ids.size+1] do
    let mut changed := false
    for q in ids do
      let mut m := can[q]!
      if m != 0 then
        for t in [:n] do
          let bit := (1:Nat) <<< t
          if (m &&& bit) != 0 then
            for e in h[q]!.2 do
              if (dest[4*t+e%4]! &&& can[e/4]!) == 0 then
                m := m - bit
                break
        if m != can[q]! then
          changed := true
          can := can.set! q m
    if !changed then break
  return (can, dest)

def paZeroInfo (a : Array Nat) (h : Array (Bool × List Nat)) : Array Nat := Id.run do
  let mut flags : Array Nat := Array.replicate h.size 0
  let mut tab : Array Nat := #[]
  for k in [:9] do
    for l in [:4] do
      tab := tab.push (paTrans a 0 k l)
  for _ in [:min 24 (9*h.size)] do
    let mut changed := false
    for q in [:h.size] do
      if h[q]!.2.isEmpty then continue
      let mut mask := flags[q]!
      for k in [:9] do
        let bit := (1:Nat) <<< k
        if (mask &&& bit) == 0 then
          for e in h[q]!.2 do
            let w := tab[4*k+e%4]!
            if w%2 == 0 && (w%4 == 2 || (flags[e/4]! &&& ((1:Nat) <<< (w/4))) != 0) then
              mask := mask ||| bit
              break
      if mask != flags[q]! then
        flags := flags.set! q mask
        changed := true
    if !changed then break
  return flags

def paColors (a : Array Nat) (h : Array (Bool × List Nat)) (b : Array Nat)
    (depth : Nat) (sensitive : Bool) : Array Nat := Id.run do
  let z := if sensitive then paZeroInfo a h else Array.replicate h.size 0
  let mut colors : Array Nat := #[]
  for q in [:h.size] do
    colors := colors.push (1024*b[q]! + 2*z[q]! + (if h[q]!.1 then 1 else 0))
  let mut count := 0
  for d in [:depth+1] do
    let mut keys : Array (Nat × Nat) := #[]
    let mut fresh : Array Nat := #[]
    for q in [:h.size] do
      let mut arcs : Nat := 0
      if d > 0 then
        for e in h[q]!.2 do
          arcs := arcs ||| ((1:Nat) <<< (4*colors[e/4]! + e%4))
      let key := (colors[q]!, arcs)
      let mut c := keys.size
      for i in [:keys.size] do
        if keys[i]! == key then
          c := i
          break
      if c == keys.size then keys := keys.push key
      fresh := fresh.push c
    colors := fresh
    if keys.size == count then break
    count := keys.size
  return colors

def paFirst (mask n : Nat) : Nat := Id.run do
  for i in [1:n] do
    if (mask &&& ((1:Nat) <<< i)) != 0 then return i
  return 0

def paExpand (g h : Array (Bool × List Nat)) (roots : List Nat)
    (can dest colors : Array Nat) : Option (Array (Bool × List Nat)) := Id.run do
  let n := g.size
  let mut reps : Array Nat := Array.replicate h.size 0
  for t in [1:n] do
    reps := reps.set! colors[t]! t
  let mut assigned : Array Nat := Array.replicate h.size 0
  let mut todo : Array (Nat × Nat) := #[]
  let mut res := g
  for q in roots do
    if can[q]! % 2 == 0 then todo := todo.push (q,0)
  for i in [:h.size + roots.length] do
    if i >= todo.size then break
    let (q,t) := todo[i]!
    for e in h[q]!.2 do
      let r := e/4
      let l := e%4
      if t < n then
        if (dest[4*t+l]! &&& can[r]!) != 0 then continue
      let mut u := assigned[r]!
      if u == 0 then
        u := paFirst can[r]! n
        if u == 0 then
          let c := colors[r]!
          u := reps[c]!
          if u == 0 then
            if res.size >= 600 then return none
            u := res.size
            res := res.push (h[r]!.1, [])
            reps := reps.set! c u
          todo := todo.push (r,u)
        assigned := assigned.set! r u
      res := paInsert res t (4*u+l)
  if res == g then return none
  for _ in [:res.size] do
    let mut changed := false
    for t in [1:res.size] do
      if !res[t]!.1 then
        let es := res[t]!.2
        if es.any (fun e => e%4 == 0 && res[e/4]!.1) then
          res := res.set! t (true, es)
          changed := true
    if !changed then break
  return some res

def paEmit (a : Array Nat) (orbit : List Nat) (g h : Array (Bool × List Nat))
    (roots : List Nat) (can dest bounds : Array Nat) : Option (List (List Int)) := Id.run do
  let n := g.size
  let mut used : Array Nat := Array.replicate h.size 0
  let mut todo : Array (Nat × Nat) := #[]
  for q in roots do
    used := used.set! q 1
    todo := todo.push (q,0)
  let mut wrows : Array (List Nat) := #[]
  let mut uses : Array Nat := Array.replicate n 0
  for i in [:60000] do
    if i >= todo.size then break
    if todo.size > 59000 then return none
    let (q,t) := todo[i]!
    let s := (q-n)/9
    let p := ((q-n)%9)/3
    let r := (q-n)%3
    if g[s]!.1 then
      let x := paFlush a p
      let y := paFlush a r
      let ok := g[t]!.2.any fun e =>
        e%4 == 2*(x%2) + y%2 && (g[e/4]!.2.any fun f =>
          f%4 == 2*(x/2) + y/2 && g[f/4]!.1)
      if !ok then return none
    wrows := wrows.push [s,p,r,t,0]
    for e in h[q]!.2 do
      let z := e/4
      let m := dest[4*t+e%4]! &&& can[z]!
      if m == 0 then return none
      let old := m &&& used[z]!
      let u := paFirst (if old == 0 then m else old) n
      if u == 0 then return none
      uses := uses.set! u (uses[u]!+1)
      if old == 0 then
        used := used.set! z (used[z]! ||| ((1:Nat) <<< u))
        todo := todo.push (z,u)
  let mut b : Array Nat := #[]
  let mut m := 2
  for x in orbit do m := max m x
  let mut finals : Array Nat := #[]
  let mut erows : Array (List Nat) := #[]
  for t in [:n] do
    b := b.push bounds[t]!
    m := max m (2*bounds[t]!+1)
    if g[t]!.1 then finals := finals.push t
    for e in g[t]!.2 do
      erows := erows.push [t,(e/2)%2,e%2,e/4]
  let mut order : Array Nat := #[]
  for _ in [1:n] do
    let mut best := 0
    for j in [1:n] do
      if !(order.contains j) then
        if best == 0 || uses[j]! > uses[best]! then best := j
    order := order.push best
  let headRows : List (List Nat) := [orbit, m :: b.toList, finals.toList, order.toList]
  let data := headRows ++ erows.toList ++ wrows.toList
  if data.length > 60000 then return none
  if data.foldl (fun k l => k + l.length) 0 > 300000 then return none
  return some (data.map fun l => l.map Int.ofNat)

def paAttempt (a : Array Nat) (orbit : List Nat) (depth : Nat) (sensitive : Bool) :
    Option (List (List Int)) := Id.run do
  let mut g := paStart
  for _ in [:400] do
    if g.foldl (fun k v => k + v.2.length) 0 > 6000 then return none
    let (h,ids,roots) := paImage a g
    let some b := paBounds h | dbg_trace s!"unbounded at {g.size}"; return none
    let (can,dest) := paSim g.size h ids
    if roots.all (fun q => can[q]! % 2 == 1) then
      return paEmit a orbit g h roots can dest b
    let colors := paColors a h b depth sensitive
    let some res := paExpand g h roots can dest colors | dbg_trace s!"expand failed at {g.size}"; return none
    g := res
  return none

def search (rows : List (List Nat)) : Option (List (List Int)) := Id.run do
  let mut a : Array Nat := #[]
  for row in rows do
    match row with
    | [q,i] =>
      if q >= 3 || i >= 2 then return none
      a := a.push (2*q+i)
    | _ => return none
  if a.size != 6 then return none
  for q in [:3] do
    let u := a[2*q]!
    if paFlush a q != u%2 + 2*paFlush a (u/2) then return none
  let mut orbit : List Nat := []
  let mut x := 0
  for _ in [:192] do
    if orbit.contains x then break
    if x >= (2:Nat)^60 then return none
    orbit := x :: orbit
    x := paTick a x
  if !(orbit.contains x) then return none
  let configs : List (Nat × Bool) :=
    [(0,false), (0,true), (1,false), (1,true), (2,false), (3,false), (5,false), (16,false)]
  for cfg in configs do
    match paAttempt a orbit cfg.1 cfg.2 with
    | some d => return some d
    | none => pure ()
  return none

def main (args : List String) : IO Unit := do
  let n := args.map String.toNat!
  let code := n[0]!
  let mut a : Array Nat := #[]
  for i in [:6] do a := a.push (code / 6^i % 6)
  let mut orbit : List Nat := []
  let mut x := 0
  for _ in [:192] do
    if orbit.contains x then break
    orbit := x :: orbit
    x := paTick a x
  match paAttempt a orbit n[1]! (n[2]! == 1) with
  | some d => IO.println s!"{code} config {n[1]!},{n[2]!}: FOUND {d.length} rows"; IO.FS.writeFile s!"cert-{code}-{n[1]!}-{n[2]!}.json" (toString d)
  | none => IO.println s!"{code} config {n[1]!},{n[2]!}: none"
