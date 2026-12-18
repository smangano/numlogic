import SmallMachineCostCases
import SmallMachineCreditCases
import SmallMachineColumn

/-! # Eventual repetition for 66 of the 100 cycling candidates at 1ee9749 -/

namespace SmallMachineCycling
open SmallMachineBound

def certified : List Nat :=
  SmallMachineCost.witnesses.map SmallMachineCost.Cert.c ++
  SmallMachineCredit.witnesses.map Prod.fst ++ SmallMachineColumn.codes

theorem every_code {c : Nat} (mem : c ∈ certified) : Cycles c := by
  simp only [certified, List.mem_append] at mem
  rcases mem with (cost | credit) | column
  · exact SmallMachineCost.every_code cost
  · exact SmallMachineCredit.every_code credit
  · exact SmallMachineColumn.every_code column

/-- The rows marked None in claude/machines/p3b.txt in their original order. -/
def candidates : List Nat :=
  [315, 321, 1494, 1617, 1710, 2457, 2469, 2574, 3510, 5016,
   5022, 5817, 5829, 6045, 8097, 9270, 9387, 9393, 9450, 9486,
   9819, 9825, 10011, 10134, 10239, 10251, 10257, 11502, 12798, 13161,
   13173, 13377, 13389, 13803, 13814, 13815, 13820, 13821, 14025, 14031,
   14036, 14037, 14235, 14246, 14247, 14252, 14253, 15867, 16953, 17169,
   17262, 18015, 18021, 18126, 19278, 20574, 21159, 23649, 24501, 24945,
   25038, 25563, 25569, 25785, 25791, 25797, 25803, 25809, 25902, 27054,
   28350, 28706, 28713, 28718, 28922, 28923, 28928, 28929, 28935, 28940,
   28941, 29132, 32808, 33147, 33153, 33672, 38985, 39417, 39633, 40338,
   40374, 40554, 40584, 40590, 41238, 41337, 42600, 44252, 44265, 44481]

def remaining : List Nat :=
  [315, 321, 1494, 2469, 5022, 9450, 10134, 10257, 11502, 13173,
   13377, 13814, 13815, 13820, 14031, 14235, 14247, 14252, 17169, 17262,
   18015, 19278, 23649, 25803, 25902, 28350, 28706, 28922, 28935, 28940,
   29132, 40338, 40374, 40554]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem census : certified.length = 66 ∧ certified.Nodup ∧
    candidates.length = 100 ∧ candidates.Nodup ∧
    (∀ c ∈ certified, c ∈ candidates) ∧ remaining.length = 34 ∧
    candidates.filter (fun c => !certified.contains c) = remaining := by
  decide +kernel

theorem handoff {c : Nat} (mem : c ∈ candidates) (other : c ∉ remaining) :
    Cycles c := by
  apply every_code
  apply Classical.byContradiction
  intro h
  apply other
  rw [← census.2.2.2.2.2.2, List.mem_filter]
  exact ⟨mem, by simp [h]⟩

end SmallMachineCycling
