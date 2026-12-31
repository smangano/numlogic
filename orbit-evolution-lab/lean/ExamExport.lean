import Lean

/-! Untrusted half of the offline examiner. Elaborate two *terms* and export
their values as data. No declaration, .olean, success message, claimed type or
axiom list in this process counts as a proof. -/
open Lean

namespace ExamExport

elab "submitted% " key:str : term <= expected => do
  let raw ← IO.FS.readFile "input.terms"
  let .ok doc := Json.parse raw | throwError "bad proposal"
  let .ok text := doc.getObjValAs? String key.getString | throwError "missing term"
  let fileName := s!"submission.{key.getString}"
  let stx ← match Parser.runParserCategory (← getEnv) `term text fileName with
    | .ok stx => pure stx
    | .error reason => throwError "expected one Lean term in {key.getString}: {reason}"
  -- Synthesize tactics with the field's line map still in scope, so e.g.
  -- a failed exact on line 2 points to submission.proof:2, not the wrapper.
  mapCoreM (withReader (fun (ctx : Core.Context) => { ctx with fileName, fileMap := FileMap.ofString text })) do
    withRef stx <| Elab.Term.withSynthesize <| Elab.Term.elabTermEnsuringType stx expected

private structure Graph where
  ids : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

private def level (l : Level) : Except String Nat := do
  let some n := l.normalize.toNat | throw "no universe parameters allowed"
  return n

private partial def pack (env : Environment) (e : Expr) : StateT Graph (Except String) Nat := do
  if let some i := (← get).ids[e]? then return i
  let rec pair (tag : String) (a b : Expr) := do
    return Json.arr #[toJson tag, toJson (← pack env a), toJson (← pack env b)]
  let row ← match e with
    | .lit (.natVal n) => pure <| Json.arr #[toJson "nat", toJson n]
    | .bvar n => pure <| Json.arr #[toJson "var", toJson n]
    | .sort u => pure <| Json.arr #[toJson "sort", toJson (← ofExcept (level u))]
    | .const n us =>
      -- Tactics can factor out a local proof. Inline it, never its type or an
      -- axiom, so the replay has only the original library and the one rule.
      if n != `Submitted.check && (env.getModuleIdxFor? n).isNone then
        let some info := env.find? n | throw "unknown reference"
        if info.value?.isNone then throw "a local axiom has no proof"
        return ← pack env (info.instantiateValueLevelParams! us)
      pure <| Json.arr #[toJson "const", toJson n.toString, toJson (← ofExcept (us.mapM level))]
    | .app f a => pair "app" f a
    | .lam _ a b _ => pair "lam" a b
    | .forallE _ a b _ => pair "forall" a b
    | .letE _ t a b _ =>
      pure <| Json.arr #[toJson "let", toJson (← pack env t), toJson (← pack env a), toJson (← pack env b)]
    | .proj n i a =>
      pure <| Json.arr #[toJson "proj", toJson n.toString, toJson i, toJson (← pack env a)]
    | .mdata _ a => return ← pack env a
    | _ => throw "expected a closed, monomorphic term with no string literals"
  let s ← get
  let i := s.nodes.size
  set ({ ids := s.ids.insert e i, nodes := s.nodes.push row } : Graph)
  return i

private def term (n : Name) : CoreM Json := do
  let some e := (← getConstInfo n).value? | throwError "missing declaration"
  match (pack (← getEnv) e).run {} with
  | .ok (root, g) => return Json.arr #[toJson root, .arr g.nodes]
  | .error why => throwError "{why}"

/-- The diagnostic path has no proof declaration, even as a placeholder. -/
def writeCheck : CoreM Unit := do
  IO.FS.writeFile "export.terms" (← term `Submitted.check).compress

def write : CoreM Unit := do
  let values := Json.arr #[← term `Submitted.check, ← term `Submitted.sound]
  IO.FS.writeFile "export.terms" values.compress

end ExamExport
