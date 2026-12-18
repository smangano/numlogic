import LatticeReplaySound
import LatticeLongActiveEval

/-! Public interfaces for candidate catalogs. The job partition and the
representatives are arbitrary inputs. The numerical bounds are fixed by
the verifier. At 84 the initial list deliberately includes 8460. Its
even parity prevents it from being the maximal label on the first A. -/
namespace Lattice2465.Replay

variable {rs : List (List Int)} {plan : Plan}

theorem certify11 (ok : verify ⟨11, 7, 35, rs⟩ plan = true) (n : Nat) :
    Counts n 11 (rs.map fun xs => binom n xs.length).sum :=
  counts n (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (fun _ h => active11_of_sweep classExhaustive h) ok

theorem certify19 (ok : verify ⟨19, 12, 295, rs⟩ plan = true) (n : Nat) :
    Counts n 19 (rs.map fun xs => binom n xs.length).sum :=
  counts n (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (fun _ h => active19_of_sweep classExhaustive h) ok

theorem certify84 (ok : verify ⟨84, 53, 8460, rs⟩ plan = true) (n : Nat) :
    Counts n 84 (rs.map fun xs => binom n xs.length).sum :=
  counts n (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (fun _ h => active84 h) ok

theorem certify103 (ok : verify ⟨103, 65, 1385, rs⟩ plan = true) (n : Nat) :
    Counts n 103 (rs.map fun xs => binom n xs.length).sum :=
  counts n (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    (fun _ h => active103 h) ok

end Lattice2465.Replay
