"""Human-written second template, adapted from OELClock.Valid.return_dvd."""

from . import d214
from .d214search import Rule, derive


def generate(goal):
    if goal == "price":
        return d214.generate()
    if goal != "clock":
        raise ValueError("unsupported goal")
    rules = [
        Rule("phase", "trajectory", (), "Induct through the first n steps.",
             """∀ i, i ≤ n → p (s i) = (p (s 0) + i) % g := by
    intro i hi
    induction i with
    | zero => exact (Nat.mod_eq_of_lt start).symm
    | succ i ih =>
      rw [step i hi, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]"""),
        Rule("return", "same label", ("trajectory",), "Use the return at tick n.",
             """p (s 0) = (p (s 0) + n) % g := by
    have last := @0 n (Nat.le_refl n)
    rw [ret] at last
    exact last"""),
        Rule("cancel", "divides", ("same label",), "Cancel the initial phase.",
             """g ∣ n := by
    have sum := Nat.mod_add_div (p (s 0) + n) g
    rw [← @0] at sum
    exact ⟨_, (Nat.add_left_cancel sum).symm⟩""")]
    steps, _, lines = derive(rules, "divides")
    source = f"""import Std

theorem clock (p s : Nat → Nat) (g n : Nat)
    (start : p (s 0) < g)
    (step : ∀ i, i < n → p (s (i+1)) = (p (s i) + 1) % g)
    (ret : s n = s 0) : g ∣ n := by
{lines}
"""
    return dict(source=source, steps=steps)
