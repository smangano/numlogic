import SmallMachineReturnWord

/-!
# Switching at a fixed point need not break survival at the next test

In these examples B fixes the encounter. After switching to A, the
next encounter still passes. Either of its two children fails.
-/
namespace SmallMachineReturnExamples
open SmallMachineSingle SmallMachineReturnWord

def DelayedExit (k x : Nat) :=
  candidate k x ∧ survives k x=true ∧ B k x=x ∧
  survives k (A k x)=true ∧ survives k (A k (A k x))=false ∧
  survives k (B k (A k x))=false

theorem depth {k x : Nat} (h : DelayedExit k x) :
    tree k 2 x=true ∧ tree k 3 x=false := by
  obtain ⟨_,s,t,u,v,w⟩ := h
  simp [tree,s,t,u,v,w]

theorem repeat_short {k x : Nat} (h : DelayedExit k x) (n : Nat) :
    passes k (List.replicate n true ++ [false]) x=true := by
  induction n with
  | zero => simp [passes,h.2.1,move,h.2.2.2.1]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,passes,h.2.1,Bool.true_and]
    change passes k _ (B k x)=true
    rw [h.2.2.1,ih]

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

/-- AAAAAAB works in the finite search through width 57. The same start
that survives the entire word at 58 exits immediately if B is taken first. -/
theorem fiftyEight :
    let x := 23086324494543814
    candidate 58 x ∧ passes 58 (List.replicate 6 false ++ [true]) x=true ∧
    passes 58 [true] x=false := by
  dsimp only
  unfold candidate
  decide +kernel

theorem seventy : DelayedExit 70 314649945869779520782 := by
  unfold DelayedExit candidate
  decide +kernel

theorem ninety : DelayedExit 90 309715541224408312661403822 := by
  unfold DelayedExit candidate
  decide +kernel

theorem no_last_switch (n : Nat) :
    ¬ Clear 70 (List.replicate n true ++ [false]) := by
  intro e
  have t := e _ seventy.1
  rw [repeat_short seventy n] at t
  contradiction

end SmallMachineReturnExamples
