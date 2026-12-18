import SmallMachineGrowthCases
import SmallMachineRegularCases
import SmallMachinePumpCases
import SmallMachinePrefix
import SmallMachineInjective
import SmallMachineSweep

/-!
# A single checked list of escaping three-state machines

The 70-code assignment is the list of None rows in claude/machines/g3.txt
at 1ee9749. The external file comparison is in claude/machines/audit_escape.py.
The proof of escape here depends only on the table number and the witnesses.
-/

namespace SmallMachineDivergence
open SmallMachineSlow

def Diverges (c : Nat) := Flushes c ∧ ∃ x, Escapes c x

-- The four strictly increasing slow tables also have stack certificates.
-- Count those four only in that list.
def direct : List Nat :=
  [29127, 8955, 13575, 18090, 33030, 33555, 12792, 21165, 24729,
   13605, 25779, 28134, 32814]

open SmallMachineInjective SmallMachinePrefix SmallMachineSweep in
theorem direct_sound {c : Nat} (mem : c ∈ direct) : Diverges c := by
  simp only [direct, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst c
  · exact ⟨by decide, _, parity_escapes⟩
  · exact ⟨by decide, _, escape_8955⟩
  · exact ⟨by decide, _, escape_13575⟩
  · exact ⟨by decide, _, escape_18090⟩
  · exact ⟨by decide, _, escape_33030⟩
  · exact ⟨by decide, _, escape_33555⟩
  · exact ⟨by decide, _, escape_12792⟩
  · exact ⟨by decide, _, escape_21165⟩
  · exact ⟨by decide, _, escape_24729⟩
  · exact ⟨by decide, _, escape_13605⟩
  · exact ⟨by decide, _, escape_25779⟩
  · exact ⟨by decide, _, escape_28134⟩
  · exact ⟨by decide, _, escape_32814⟩

def certified : List Nat :=
  SmallMachinePump.witnesses.map Prod.fst ++
  SmallMachineGrowth.witnesses.map SmallMachineGrowth.Certificate.c ++
  SmallMachineRegular.witnesses.map Prod.fst ++ direct

theorem escape {c : Nat} (mem : c ∈ certified) : Diverges c := by
  simp only [certified, List.mem_append] at mem
  rcases mem with ((pump | growth) | regular) | other
  · exact SmallMachinePump.every_code pump
  · exact SmallMachineGrowth.every_code growth
  · exact SmallMachineRegular.every_code regular
  · exact direct_sound other

def assigned : List Nat :=
  [1611, 2235, 2241, 2247, 2352, 3726, 4806, 5811, 6020, 6027, 6243,
   8955, 11286, 12582, 12792, 13160, 13166, 13167, 13172, 13575, 13599,
   13604, 13605, 13791, 13796, 14007, 15873, 16731, 17010, 17046, 17163,
   17226, 18003, 18027, 18090, 19062, 20358, 20918, 20924, 21165, 21566,
   21567, 21572, 23643, 24483, 24507, 24729, 25779, 28134, 28707, 28719,
   28724, 28934, 29127, 29342, 29343, 29348, 32562, 32598, 32778, 32814,
   33030, 33456, 33555, 37124, 40806, 40986, 41232, 41331, 44900]

def remaining : List Nat := [1611, 11286, 20358, 23643, 28707, 28724]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem census : certified.length = 398 ∧ certified.Nodup ∧
    assigned.length = 70 ∧ assigned.Nodup ∧
    assigned.filter (fun c => !certified.contains c) = remaining ∧
    (assigned.filter certified.contains).length = 64 := by
  decide +kernel

theorem handoff {c : Nat} (mem : c ∈ assigned) (other : c ∉ remaining) :
    Flushes c ∧ ∃ x, Escapes c x := by
  apply escape
  apply Classical.byContradiction
  intro h
  apply other
  rw [← census.2.2.2.2.1, List.mem_filter]
  exact ⟨mem, by simp [h]⟩

end SmallMachineDivergence
