import D214Schema
import SmallMachineBound
import OELStep

open OELStep SmallMachineBound SmallMachineSlow SmallMachinePump

theorem D214.fromValid {c g : Nat} {r : Reader} {tab : List Node}
    (h : Valid c g r tab) : Cycles c := by
  refine ⟨h.1, fun x => D214.recovered (price r) (advance r) (pay r) (run c x) g
    (price_step r) h.pay_pos h.2.1 ?_⟩
  intro i
  rw [run_add]
  exact h.nonincrease _
