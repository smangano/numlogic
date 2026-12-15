-- Cross-check of Codex's copy-flip modules against claude-machines numbers.
-- Build SmallMachineSlow, Pump, Bound, Regular, Parents, CopyRaw first, then: LEAN_PATH=. lean claude-machines/CheckCopyFlip.lean
import SmallMachineParents
import SmallMachineCopyRaw
open SmallMachineSlow SmallMachineParents
#eval (List.range 40).map (fun x => tick 1494 x)
#eval (List.range 40).map (fun x => tick 14031 x)
#eval (List.range 40).map (fun x => tick 18015 x)
-- cycles from claude-machines/cycles.c: run for one period must return
#eval [run 1494 380697769577 12, run 1494 99797635937393774 12, run 1494 95005749017 18, run 1494 155 18, run 1494 11 3]
-- rewind along the parity word of the 12-cycle must give the cycle point back
def par (c x : Nat) (n : Nat) : List Bit := (List.range n).map (fun i => low (run c x i))
#eval rewind 1494 (par 1494 380697769577 12) 380697769577
#eval rewind 1494 (par 1494 4496667 30) (run 1494 4496667 30)
-- the unshifted scan: width after 190 ticks from the 31-wire climber
#eval SmallMachineRegular.width (SmallMachineCopyRaw.orbit 4496667 190)
#eval (SmallMachineCopyRaw.orbit 12345 (2^8)) % 2^8
#print axioms SmallMachineParents.prescribed
#print axioms SmallMachineParents.both
#print axioms SmallMachineCopyRaw.no_repeat
#print axioms SmallMachineCopyRaw.late_record
#print axioms SmallMachineCopyRaw.prefix_return
#print axioms SmallMachineCopyRaw.width_rule
