import D216Task
import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms

/-!
D2.16. A trusted host owns D216.Target and the declaration. The input is
data for a closed kernel expression. No input syntax, imported module,
declaration name, type of the final theorem, tactic or metaprogram is run.
-/

namespace D216Gate
open Lean

/-- Restrict constant references to the challenge and its transitive imports.
Importing the decoder must not enlarge the proposer's library. -/
private def allowedModules (env : Environment) : NameSet := Id.run do
  let mut allowed : NameSet := ({} : NameSet).insert `D216Task
  for i in [:env.header.modules.size] do
    let k := env.header.modules.size - 1 - i
    if allowed.contains env.header.modules[k]!.module then
      for dep in env.header.moduleData[k]!.imports do
        allowed := allowed.insert dep.module
  return allowed

private def readLevel (j : Json) : Except String Level := do
  let n ← j.getNat?
  if n > 16 then throw "invalid universe"
  return Level.ofNat n

private def permittedAxiom (ax : Name) : Bool :=
  #[`propext, `Classical.choice, `Quot.sound].contains ax

/-- Inspect dependencies before reduction. An imported helper may itself
refer to interpreter-backed reduction. In Lean 4.29 such a helper depends
on Lean.trustCompiler or a native reflection axiom. Share the visited set
across references and keep the independent audit of the final theorem. -/
private def preflight (env : Environment) (e : Expr) : CoreM Unit := do
  let visit : CollectAxioms.M Unit := e.getUsedConstants.forM CollectAxioms.collect
  let (_, deps) := (visit.run env).run {}
  for ax in deps.axioms do
    unless permittedAxiom ax do throwError "D216_REJECT: disallowed axiom {ax}"

/-- Decode only explicit, closed terms. Binder indices count from the inside. -/
private partial def decode (env : Environment) (allowed : NameSet)
    (j : Json) (depth : Nat) : Except String Expr := do
  let children ← j.getArr?
  let arg := fun i => j.getArrVal? i
  let visit : Nat → Except String Expr := fun i => do decode env allowed (← arg i) depth
  let body : Nat → Except String Expr := fun i => do decode env allowed (← arg i) (depth+1)
  match (← (← arg 0).getStr?), children.size with
  | "nat", 2 => return mkRawNatLit (← (← arg 1).getNat?)
  | "sort", 2 => return mkSort (← readLevel (← arg 1))
  | "var", 2 =>
    let n ← (← arg 1).getNat?
    if n ≥ depth then throw "loose bound variable"
    return mkBVar n
  | "const", 3 =>
    let name := (← (← arg 1).getStr?).toName
    if #[`Lean.reduceBool, `Lean.reduceNat, `Lean.ofReduceBool, `Lean.ofReduceNat,
         `Lean.trustCompiler].contains name then throw "native reduction is outside the proof language"
    let some idx := env.getModuleIdxFor? name | throw "unknown constant"
    unless allowed.contains env.header.modules[idx]!.module do
      throw "constant outside the challenge"
    let some info := env.find? name | throw "unavailable constant"
    if info.isUnsafe || name == `sorryAx then throw "forbidden constant"
    let levels ← (← (← arg 2).getArr?).toList.mapM readLevel
    unless levels.length == info.levelParams.length do throw "wrong universe count"
    return mkConst name levels
  | "lam", 3 => return mkLambda `x .default (← visit 1) (← body 2)
  | "forall", 3 => return mkForall `x .default (← visit 1) (← body 2)
  | "let", 4 => return mkLet `x (← visit 1) (← visit 2) (← body 3)
  | "app", n =>
    if n < 3 then throw "missing argument"
    let mut term ← visit 1
    for i in [2:n] do
      term := mkApp term (← visit i)
    return term
  | _, _ => throw "invalid term"

/-- Run only the kernel type checker. A resource failure is not a rejection. -/
def check (payload : String) : CoreM Unit := do
  let env ← getEnv
  let .ok data := Json.parse payload | throwError "invalid gate encoding"
  let value ← match decode env (allowedModules env) data 0 with
    | .ok e => pure e
    | .error msg => throwError "D216_REJECT: {msg}"
  preflight env value
  let decl := Declaration.thmDecl {
    name := `D216.accepted, levelParams := [], type := mkConst `D216.Target, value }
  match env.addDeclCore (Core.getMaxHeartbeats (← getOptions)).toUSize decl none true with
  | .ok checked => setEnv checked
  | .error (.declTypeMismatch ..) => throwError "D216_REJECT: ill-typed term or wrong target"
  | .error (.appTypeMismatch _ _ app _ _) =>
    let head := app.getAppFn.constName?.getD `function
    throwError "D216_REJECT: argument {app.getAppNumArgs} of {head} has the wrong type"
  | .error (.exprTypeMismatch ..) => throwError "D216_REJECT: expression type mismatch"
  | .error (.letTypeMismatch ..) => throwError "D216_REJECT: let value does not match its declared type"
  | .error (.funExpected ..) => throwError "D216_REJECT: application needs a function"
  | .error (.typeExpected ..) => throwError "D216_REJECT: expected a type in the binder"
  | .error .deepRecursion => throwError "D216_RESOURCE: kernel recursion limit"
  | .error .deterministicTimeout => throwError "D216_RESOURCE: kernel heartbeat limit"
  | .error .excessiveMemory => throwError "D216_RESOURCE: kernel memory limit"
  | .error err => throwKernelException err
  for ax in ← collectAxioms `D216.accepted do
    unless permittedAxiom ax do
      throwError "D216_REJECT: disallowed axiom"

end D216Gate
