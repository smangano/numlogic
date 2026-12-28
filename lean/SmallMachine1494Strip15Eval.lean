import SmallMachine1494Strip15Table

/-!
# Slow replay of the fifteen-cell certificate

This is the sole compiler-trusted computation for the bound. The
soundness theorem and the count of possible endings use no native axiom.
-/

namespace SmallMachine1494.Strip15

theorem verified : replay table = true := by native_decide

end SmallMachine1494.Strip15
