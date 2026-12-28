import SmallMachine1494Lift

/-!
# Common suffix of the depth-14 exceptions

The three words in Claude's search surviving the eleven-cut test
are this word, 122 followed by it, and 130122 followed by it.
The tree checker verifies suffix membership from the actual labels.
-/

namespace SmallMachine1494Symbolic.Twelve
open SmallMachine1494Lift

def core : List Tag :=
  [1,2,3,3,2,3,2,1,0,2,0,2,3,0,3,0,2,1,2,0,0,2,3,3,0,0,2,1,0,0,0,2,2,3,3,
   3,2,3,2,3,0,0,2,1,2,2,1,0,2,2,3,0,3,0,3,0,0,0,2,1,0,2,1,2,0,2,3,2,3]

end SmallMachine1494Symbolic.Twelve
