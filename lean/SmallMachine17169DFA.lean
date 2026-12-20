import SmallMachine17169

/-! Binary readers for the fixed score on table 17169.
Read the ordinary bits low first, starting in state zero. -/

namespace SmallMachine17169

structure DFA where
  rows : List (Nat × Nat × Bool)

namespace DFA

def row (d : DFA) (q : Nat) := d.rows[q]?.getD (0, 0, false)
def go (d : DFA) (q b : Nat) := if b = 0 then (d.row q).1 else (d.row q).2.1
def ok (d : DFA) (q : Nat) := (d.row q).2.2

def read (d : DFA) (q x : Nat) : Bool :=
  if x = 0 then d.ok q else d.read (d.go q (x%2)) (x/2)
termination_by x
decreasing_by omega

theorem read_zero (d : DFA) (q : Nat) : d.read q 0 = d.ok q := by
  rw [read, if_pos rfl]

theorem read_step (d : DFA) (q x : Nat) (hx : 0 < x) :
    d.read q x = d.read (d.go q (x%2)) (x/2) := by
  rw [read, if_neg (Nat.ne_of_gt hx)]

end DFA
end SmallMachine17169
