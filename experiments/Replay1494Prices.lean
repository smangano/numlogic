import SmallMachine1494PriceBarrier

/-!
Run with lake env lean experiments/Replay1494Prices.lean after lake build.
Check the printed words against the numeric witnesses in the kernel proof.
-/

open SmallMachine1494QPrice SmallMachine1494Psi SmallMachineSlow

private def display (w : List State) : String :=
  String.ofList (w.map fun a => if a = 0 then 'A' else if a = 1 then 'B' else 'C')

#guard display u == "CACACBAAAAAAACACBBBBACBA"
#guard display (orbit u 21) == "CACACBAAAAAAACBAAAACACACAAA"
#guard display v == "CACACBAAAAAAACACBBBBAAAACAAA"
#guard display (orbit v 21) == "CACACBAAAAAAACACBBBBACACBBBBBBA"

#print axioms check_iff
#print axioms duration_of_price
#print axioms linear_of_price
#print axioms ledger
#print axioms joint_drift
#print axioms no_local_price
#print axioms no_nat_price
#print axioms no_local_phases
