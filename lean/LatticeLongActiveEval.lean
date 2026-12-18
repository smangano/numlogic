import LatticeLongActive
import LatticeCatalogEval

/-!
# Active counts for any signed tuple of least period 84 or 103

The existing catalog evaluation excludes nonnegative tuples. The only
additional native decision checks two small boxes of negative supports.
-/
namespace Lattice2465

theorem longActiveVerified : longActiveCheck = true := by native_decide

theorem active84 {n : Nat} {z : Fin n → Int} (h : Least z 84) :
    activeCount z 84 = 53 :=
  active84_of_checks classExhaustive longActiveVerified h

theorem active103 {n : Nat} {z : Fin n → Int} (h : Least z 103) :
    activeCount z 103 = 65 :=
  active103_of_checks classExhaustive longActiveVerified h

end Lattice2465
