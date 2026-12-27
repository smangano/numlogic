import SmallMachine1494SymbolicPrefix

/-!
# A finite basis of compulsory factors

These words describe the common factors in the tested height interval
from 256 to 4096. The two inclusions are proved separately.
-/
namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

def tops : List (List Tag) :=
  [[0,0,2], [0,2,1], [0,2,3,3,0], [2,1,2,0,0],
   [1,2,3,3,2,3], [0,2,3,0,3,0,2], [2,1,0,2,0,2,3,0], [2,3,3,2,3,2,1,0,2]]

end SmallMachine1494Symbolic
