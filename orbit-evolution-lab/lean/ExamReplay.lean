import ExamBank
import Lean.Elab.Command
import Lean.Data.Json
import Lean.Util.CollectAxioms

/-! Trusted half of the offline examiner. Reconstruct two closed expressions,
in order, in a new environment. The author of the rule never supplies either
type. No module from elaboration is imported. Based on D216Gate. -/
namespace ExamReplay
open Lean

abbrev Test := Nat → List (List Int) → Bool

def Sound (f : Test) : Prop :=
  ∀ c d, f c d = true → ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run c x t ≤ b

private def bank (env : Environment) : NameSet := Id.run do
  let mut allowed : NameSet := ({} : NameSet).insert `ExamBank
  for i in [:env.header.modules.size] do
    let k := env.header.modules.size - 1 - i
    if allowed.contains env.header.modules[k]!.module then
      for dep in env.header.moduleData[k]!.imports do
        allowed := allowed.insert dep.module
  return allowed

private def reference (env : Environment) (modules : NameSet) (proof : Bool)
    (s : String) : Except String Name := do
  let n := s.toName
  if proof && n == `Submitted.check then return n
  let some idx := env.getModuleIdxFor? n | throw s!"outside the public library: {n}"
  unless modules.contains env.header.modules[idx]!.module do throw s!"outside the bank: {n}"
  let some info := env.find? n | throw "unknown constant"
  if info.isUnsafe || #[`sorryAx, `Lean.reduceBool, `Lean.reduceNat,
      `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains n then
    throw "forbidden constant"
  return n

private def level (j : Json) : Except String Level := do
  let u ← j.getNat?
  if u > 16 then throw "invalid universe"
  return Level.ofNat u

/-- Postorder graph. The process writing it has no authority over declarations. -/
private def decode (env : Environment) (proof : Bool) (j : Json) : Except String Expr := do
  let modules := bank env
  let mut nodes : Array Expr := #[]
  let entries ← (← j.getArrVal? 1).getArr?
  if entries.size > 65536 then throw "oversized graph"
  for row in entries do
    let arg := fun i => row.getArrVal? i
    let child : Nat → Except String Expr := fun i => do
      let some v := nodes[(← (← arg i).getNat?)]? | throw "invalid graph reference"
      pure v
    let name : Nat → Except String Name := fun i => do reference env modules proof (← (← arg i).getStr?)
    let e ← match (← (← arg 0).getStr?), (← row.getArr?).size with
      | "nat", 2 => pure <| mkRawNatLit (← (← arg 1).getNat?)
      | "var", 2 => pure <| mkBVar (← (← arg 1).getNat?)
      | "sort", 2 => pure <| mkSort (← level (← arg 1))
      | "const", 3 => do
        let us ← (← (← arg 2).getArr?).toList.mapM level
        pure <| mkConst (← name 1) us
      | "app", 3 => pure <| mkApp (← child 1) (← child 2)
      | "lam", 3 => pure <| mkLambda `x .default (← child 1) (← child 2)
      | "forall", 3 => pure <| mkForall `x .default (← child 1) (← child 2)
      | "let", 4 => pure <| mkLet `x (← child 1) (← child 2) (← child 3)
      | "proj", 4 => pure <| mkProj (← name 1) (← (← arg 2).getNat?) (← child 3)
      | _, _ => throw "invalid expression node"
    nodes := nodes.push e
  let some e := nodes[(← (← j.getArrVal? 0).getNat?)]? | throw "missing root"
  if e.hasLooseBVars then throw "loose variable"
  return e

private def install (proof : Bool) (j : Json) : CoreM Unit := do
  let env ← getEnv
  let value ← match decode env proof j with
    | .ok expr => pure expr
    | .error msg => throwError "bad rule: {msg}"
  let visit : CollectAxioms.M Unit := value.getUsedConstants.forM CollectAxioms.collect
  let (_, deps) := (visit.run env).run {}
  for ax in deps.axioms do
    if !proof && ax == `Classical.choice then
      throwError "the check depends on classical choice"
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "forbidden axiom: {ax}"
  let decl := if proof then Declaration.thmDecl {
      name := `Submitted.sound, levelParams := [],
      type := mkApp (mkConst ``Sound) (mkConst `Submitted.check), value }
    else Declaration.defnDecl {
      name := `Submitted.check, levelParams := [], type := mkConst ``Test, value,
      hints := .abbrev, safety := .safe }
  match env.addDeclCore (Core.getMaxHeartbeats (← getOptions)).toUSize decl none true with
  | .ok checked => setEnv checked
  | .error err => throwKernelException err

def replay : CoreM Unit := do
  let raw ← IO.FS.readFile "input.terms"
  let .ok (.arr #[f,h]) := Json.parse raw | throwError "invalid rule package"
  install false f
  install true h

/-- Diagnostic path. Install only the Boolean function. There is no
`Submitted.sound` declaration or proof of boundedness in this module. -/
def replayCheck : CoreM Unit := do
  let raw ← IO.FS.readFile "input.terms"
  let .ok (.arr #[f]) := Json.parse raw | throwError "expected one check"
  install false f

end ExamReplay
