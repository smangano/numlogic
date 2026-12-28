import OELGroupingJoint
import Reader14
import Reader27
import Reader29
import Reader42

namespace Joint1494
open OELGrouping

abbrev Label := Fin 8 × Fin 8 × Fin 13 × Fin 14

def vertex (x : Nat) : Label :=
  (Reader14.vertex x, Reader27.vertex x, Reader29.vertex x, Reader42.vertex x)

def prices (v : Label) : Int × Int × Int × Int :=
  (Reader14.potential v.1, Reader27.potential v.2.1,
   Reader29.potential v.2.2.1, Reader42.potential v.2.2.2)

def Tight (s t : Label) (m : Int) : Prop :=
  let (i,j,k,l) := prices s
  let (u,v,w,z) := prices t
  4*m-1 = i-u ∧ 4*m-1 = j-v ∧ 4*m-1 = k-w ∧ 4*m-1 = l-z

instance (s t : Label) (m : Int) : Decidable (Tight s t m) := by
  unfold Tight
  dsimp only
  infer_instance

end Joint1494
