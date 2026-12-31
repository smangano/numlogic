import D217Checked
import Lean.Elab.Command
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
Host-only measurements after replay. This file is never imported by a proposal.
The traversal is the kernel-environment walk used by Lean's `#print axioms`.
See Lean 4.29.0 Lean/Util/CollectAxioms.lean and Lean/Util/Reprove.lean.
-/

namespace D218Audit
open Lean Meta

/-- Reprove the original *type* in a fresh goal. Use only its hypotheses and
the arithmetic core of `omega`. The resulting proof never enters the proposal. -/
private def replaceBody (info : ConstantInfo) : MetaM String := do
  let goal ← mkFreshExprMVar info.type
  -- Lean 4.29's falseOrByContra inspects the target in the caller's local
  -- context. Introduce the binders first so even a target like p in
  -- (p : Prop) → p → p can be inspected in the context that owns it.
  let (_, body) ← goal.mvarId!.intros
  if let some g ← body.withContext body.falseOrByContra then
    g.withContext do
      Elab.Tactic.Omega.omega (← getLocalHyps).toList g
  let value ← instantiateMVars goal
  let probe := `D218Audit.replacement
  let decl := Declaration.thmDecl {
    name := probe, levelParams := info.levelParams, type := info.type, value }
  let env ← getEnv
  match env.addDeclCore (Core.getMaxHeartbeats (← getOptions)).toUSize decl none true with
  | .ok checked =>
    let (_, deps) := ((CollectAxioms.collect probe).run checked).run {}
    if deps.visited.contains info.name then throwError "circular replacement"
    for ax in deps.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected replacement axiom {ax}"
    return "proved"
  | .error (.deterministicTimeout ..) | .error (.deepRecursion ..)
  | .error (.excessiveMemory ..) => return "resource"
  | .error err => throwKernelException err

private def measure (info : ConstantInfo) : CoreM String := do
  try
    withCurrHeartbeats (replaceBody info).run'
  catch ex =>
    if ex.isMaxHeartbeat || ex.isMaxRecDepth then return "resource"
    -- Only the pinned tactic's ordinary failure is a miss.
    if (← ex.toMessageData.toString).startsWith "omega could not prove the goal:" then
      return "miss"
    throw ex

/-- Walk through generated auxiliaries too. Report only submitted names, one
row per definition or lemma, including those absent from the checked term. -/
def audit : CoreM Unit := do
  let env ← getEnv
  let root := `Proposal.accepted
  let some idx := env.getModuleIdxFor? root | throwError "missing proof"
  let (_, deps) := ((CollectAxioms.collect root).run env).run {}
  for info in env.header.moduleData[idx]!.constants do
    let .str `Proposal name := info.name | continue
    unless name.startsWith "u_" do continue
    let status ← if !deps.visited.contains info.name then pure "unused"
      else if let .thmInfo _ := info then measure info
      else pure "definition"
    IO.println s!"D218 {name} {status}"

end D218Audit

run_elab D218Audit.audit
