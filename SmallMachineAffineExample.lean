import SmallMachineAffineCycle

/-!
# An exact return of the half policy, with a surviving unused edge

At width 67 the policy selects A and pays only 20 odd inputs in 68
ticks. The control term exactly restores the original state. The start
is not a trap since B followed by either choice fails the test.
-/
namespace SmallMachineAffineExample
open SmallMachineSingle SmallMachineReturnWord SmallMachineOddBudget SmallMachineAffineCycle

def seed := 2961864581021047958
def other := 11845674966493524422

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fork :
    candidate 67 seed ∧ survives 67 seed=true ∧
    A 67 seed=seed ∧ B 67 seed=other ∧ survives 67 other=true ∧
    survives 67 (A 67 other)=false ∧ survives 67 (B 67 other)=false := by
  simp only [candidate]
  decide +kernel

theorem choice :
    score 67 seed=20 ∧ score 67 other=18 ∧ pick 67 (67/2-1) seed=false ∧
      length 67 false=68 ∧ paid 67 seed false=20 := by
  decide +kernel

theorem balance :
    (moveTerms 67 seed false).ordinary=34950188247512382730 ∧
    (moveTerms 67 seed false).control=5923729161972114845 ∧
    ((2:Int)^68-3^20)*seed=34950188247512382730+2^67*5923729161972114845 := by
  decide +kernel

theorem repeatA (n : Nat) :
    passes 67 (List.replicate n false) seed=true ∧
    target 67 (List.replicate n false) seed=seed := by
  have ok := fork.2.1
  have fixed : move 67 false seed=seed := fork.2.2.1
  induction n with
  | zero => exact ⟨ok,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,passes,target,ok,fixed,Bool.true_and]
    exact ih

theorem escapes (b : Bool) : passes 67 [true,b] seed=false := by
  obtain ⟨_,s,_,r,t,p,q⟩ := fork
  cases b <;> simp [passes,move,s,r,t,p,q]

end SmallMachineAffineExample
