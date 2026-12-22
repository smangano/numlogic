import SmallMachine14247
import SmallMachineRegular
import SmallMachinePump

/-!
# What a linear entry deadline would imply on table 14247

The target consists of the known two-cycle and six-cycle. Six ticks
return every member to itself, possibly before six ticks as well.
The existence of a uniform additive constant remains a question.
-/

namespace SmallMachine14247
open SmallMachineSlow SmallMachineBound
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

def OnCycle (x : Nat) : Prop := x ∈ [0,1,15,29,58,117,30,59]

instance (x : Nat) : Decidable (OnCycle x) := by
  unfold OnCycle
  infer_instance

private theorem target_check :
    ∀ x ∈ [0,1,15,29,58,117,30,59], OnCycle (tick 14247 x) ∧ run 14247 x 6 = x := by
  decide +kernel

theorem OnCycle.tick_mem {x : Nat} (hx : OnCycle x) : OnCycle (tick 14247 x) :=
  (target_check x hx).1

theorem OnCycle.six {x : Nat} (hx : OnCycle x) : run 14247 x 6 = x :=
  (target_check x hx).2

theorem OnCycle.later {x : Nat} (hx : OnCycle x) (t : Nat) :
    OnCycle (run 14247 x t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact ih.tick_mem

theorem onCycle_mono {x i j : Nat} (hi : OnCycle (run 14247 x i)) (le : i ≤ j) :
    OnCycle (run 14247 x j) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add]
  exact hi.later t

def Deadline (c : Nat) : Prop := ∀ x, OnCycle (run 14247 x (2 * width x + c))

theorem deadline_iff (c : Nat) :
    (∀ x, ∃ t ≤ 2 * width x + c, OnCycle (run 14247 x t)) ↔ Deadline c := by
  constructor
  · intro entry x
    obtain ⟨t,le,hit⟩ := entry x
    exact onCycle_mono hit le
  · exact fun h x => ⟨_,Nat.le_refl _,h x⟩

theorem Deadline.cycles {c : Nat} (h : Deadline c) : Cycles 14247 := by
  refine ⟨flushes, fun x => ?_⟩
  let t := 2 * width x + c
  exact ⟨t,t+6,by omega,by rw [run_add _ _ t 6]; exact (h x).six.symm⟩

/-- Missing the target at one tick certifies a lower bound on every
proposed deadline, without checking all earlier ticks. -/
theorem Deadline.lower {c x t : Nat} (h : Deadline c) (miss : ¬ OnCycle (run 14247 x t)) :
    t + 1 ≤ 2 * width x + c :=
  Nat.lt_of_not_ge fun le => miss (onCycle_mono (h x) le)

theorem witness22616 :
    width 22616 = 15 ∧ run 14247 22616 32 = 10 ∧ run 14247 22616 33 = 29 := by
  decide +kernel

theorem Deadline.three_le {c : Nat} (h : Deadline c) : 3 ≤ c := by
  have miss : ¬ OnCycle (run 14247 22616 32) := by
    rw [witness22616.2.1]
    decide
  have lo := h.lower miss
  rw [witness22616.1] at lo
  omega

end SmallMachine14247
