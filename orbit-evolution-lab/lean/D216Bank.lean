import SmallMachineBound

/-! Public helpers. No scanner table or goal is selected in this file. -/
namespace D216
open SmallMachineSlow

def weights (a b d : Nat) (q : State) : Nat :=
  if q.val = 0 then a else if q.val = 1 then b else d

/-- A convenience wrapper for the implicit decidability argument.
It only establishes the local credit obligations. -/
theorem reflect (c a b d : Nat)
    (h : decide (Increases c (weights a b d)) = true) :
    Increases c (weights a b d) :=
  of_decide_eq_true h

end D216
