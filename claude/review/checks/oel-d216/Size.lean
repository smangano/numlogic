import Lean
open Lean

/-- Tree size (no sharing), which is what the D2.16 term format charges. -/
partial def size (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => return 1 + (← size f) + (← size a)
    | .lam _ t b _ | .forallE _ t b _ => return 1 + (← size t) + (← size b)
    | .letE _ t v b _ => return 1 + (← size t) + (← size v) + (← size b)
    | .mdata _ b => size b
    | .proj _ _ b => return 1 + (← size b)
    | _ => pure 1
  modify (·.insert e n)
  return n

def free (m : Name) : Bool :=
  [`Init, `Std, `SmallMachineSlow, `SmallMachineBound].contains m.getRoot

/-- Everything the proof needs that the gate does not already offer by name. -/
partial def closure (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let some i := env.getModuleIdxFor? n | return seen
  if free env.header.modules[i]!.module then return seen
  let some c := env.find? n | return seen
  let mut s := seen.insert n
  let used := c.type.getUsedConstants ++ (c.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])
  for u in used do s := closure env u s
  return s

def report (mods : Array Name) (n : Name) : IO Unit := do
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := false)
  let s := closure env n {}
  let mut total := 0
  let mut root := 0
  for m in s.toList do
    let some c := env.find? m | continue
    let v := (c.value? (allowOpaque := true)).getD (.sort .zero)
    let k := (size v).run' {} |>.run
    total := total + k
    if m == n then root := k
  IO.println s!"{n}: own term {root} nodes; with the {s.size} constants the gate does not offer: {total} nodes"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  report #[args[0]!.toName] args[1]!.toName
