"""D2.15 controls. Each stock attempt has its own fresh Lean environment."""

import json
import os
import subprocess

from . import weighted_kernel
from .d214apply import _audit


# Frozen targets. Do not import the reference proofs or the clock extension.
PRICE = """(p next fee : Nat → Nat → Nat) (s : Nat → Nat) (g : Nat)
    (fold : ∀ q x, 0 < x → p q x = (fee q (x%2)) + (p (next q (x%2)) (x/2)))
    (charge : ∀ q b, 0 < fee q b)
    (stride : 0 < g)
    (change : ∀ i, p 0 (s (i+g)) ≤ p 0 (s i)) :
    ∃ i j, i < j ∧ s i = s j"""
CLOCK = """(p s : Nat → Nat) (g n : Nat)
    (start : p (s 0) < g)
    (step : ∀ i, i < n → p (s (i+1)) = (p (s i) + 1) % g)
    (ret : s n = s 0) : g ∣ n"""
GOALS = {"price": PRICE, "clock": CLOCK,
         "positive": "(a b : Nat) (h : a < b) : a < b",
         "negative": "(a : Nat) : a+1 ≤ a"}
TACTICS = ("try?", "grind", "solve_by_elim", "simp_all", "omega")


def schedule():
    for goal in ("positive", "negative", "price", "clock"):
        for context in (("Std", "D214Base") if goal in ("price", "clock") else ("Std",)):
            for tactic in TACTICS:
                yield goal, context, tactic
    for goal, variables in (("price", ("g",)), ("clock", ("g", "n"))):
        for var in variables:
            yield goal, "induction", f"induction {var} <;> grind"


def _diagnose(errors, tactic):
    # Inspect every diagnostic. Syntax errors, unknown constants and
    # misconfiguration invalidate a run. Never infer a proof from messages.
    if not errors:
        raise RuntimeError("failed Lean process without a diagnostic")
    resource = False
    for msg in errors:
        text = msg["data"]
        if "maximum number of heartbeats" in text or "deterministic timeout" in text:
            resource = True
        elif tactic == "solve_by_elim" and text == "failed":
            continue
        elif not text.startswith(("unsolved goals", "`grind` failed", "Tactic `grind` failed",
                                  "Tactic `try?` failed", "Tactic `solve_by_elim` failed",
                                  "omega could not prove", "simp_all made no progress")):
            raise RuntimeError(f"unexpected Lean diagnostic: {text[:300]}")
    return "resource" if resource else "open"


def attempt(goal, context, tactic, base):
    header = "D214Base" if context == "D214Base" else "Std"
    source = f"""import {header}
set_option maxHeartbeats 200000
theorem candidate {GOALS[goal]} := by
  {tactic}
"""
    with weighted_kernel._workspace() as (folder, compile_module, replay):
        if header == "D214Base":
            compile_module(header, base)
        (folder / "Trial.lean").write_text(source, encoding="utf-8")
        env = {k: os.environ[k] for k in ("PATH", "HOME", "ELAN_HOME") if k in os.environ}
        env.update(LEAN_PATH=str(folder), LEAN_NUM_THREADS="2", ELAN_TOOLCHAIN=weighted_kernel._PIN)
        try:
            result = subprocess.run(
                ["lean", "-j2", "-M8192", "-DwarningAsError=true", "--json",
                 "-o", "Trial.olean", "Trial.lean"], cwd=folder, env=env,
                capture_output=True, encoding="utf-8", timeout=120)
        except subprocess.TimeoutExpired:
            return "resource"
        if result.stderr or result.returncode not in (0, 1):
            raise RuntimeError(f"Lean invocation failed ({result.returncode}): {result.stderr[:300]}")
        diagnostics = [json.loads(s) for s in result.stdout.splitlines() if s.strip()]
        errors = [d for d in diagnostics if d["severity"] == "error"]
        if result.returncode:
            return _diagnose(errors, tactic)
        if errors:
            raise RuntimeError("Lean returned success with errors")
        replay((["D214Base"] if header == "D214Base" else []) + ["Trial"])
        _audit(compile_module, "Trial", ["candidate"])
        return "proved"


def run(base):
    trials = []
    for goal, context, tactic in schedule():
        verdict = attempt(goal, context, tactic, base)
        if goal in ("positive", "negative") and verdict != (
                "proved" if goal == "positive" else "open"):
            raise RuntimeError(f"broken {goal} control for {tactic}: {verdict}")
        trials.append(dict(goal=goal, context=context, tactic=tactic, verdict=verdict))
    return trials
