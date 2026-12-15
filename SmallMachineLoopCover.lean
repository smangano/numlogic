import SmallMachineLoopData

/-!
# A positive loop in at most nine pairs at every width k ≥ 5

The orbit of this loop need not contain zero. Whether an appropriate loop
belongs to the component of zero is a further reachability question.
-/
namespace SmallMachineLoopCover
open SmallMachineLoopCheck

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem checked : tiles.all valid = true := by decide +kernel

def covers (i : Nat) : Bool := tiles.any (fun s => i%s.period == s.slot)

theorem complete : (List.range 360).all covers = true := by decide +kernel

theorem small : (List.range 22).all (fun i =>
    let t := early (i+5)
    good ⟨2^(i+5),0⟩ ⟨t.1,0⟩ t.2) = true := by decide +kernel

theorem nine {k : Nat} (hk : 5≤k) : Short (2^k) := by
  by_cases big : 27≤k
  · have h := List.all_eq_true.mp complete ((k-1)%360)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    obtain ⟨s,mem,e⟩ := List.any_eq_true.mp h
    exact lift big (List.all_eq_true.mp checked _ mem) (by simpa using e)
  · have h := List.all_eq_true.mp small (k-5) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hk] at h
    simpa [val] using short h 0

theorem positive_loop {k : Nat} (hk : 5≤k) :
    ∃ z w, z<2^k ∧ 0<w ∧ SmallMachineReturns.Path (2^k) z z w :=
  positive (nine hk)

end SmallMachineLoopCover
