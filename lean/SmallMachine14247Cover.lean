import SmallMachine14247Window

/-!
# Checking a scanner column directly on two tries

The source path names the old states. Each state determines a child of
the target trie and the bit passed to the next state. When the column
grows the stack, append the next state of a fresh A at the end.
-/

namespace SmallMachine14247.Window
open SmallMachineSlow Column Column.Trie

/-- The two rows at a pair of nodes specialize the table of 14247.
The proof below checks their choices against the actual scanner. -/
def coversBit (grow : Bool) (a b : Trie) (bit : Bit) : Bool :=
  match a with
  | empty => true
  | leaf => if grow then mem b [next 14247 0 bit] else mem b []
  | node x y z =>
    match b with
    | node u v w =>
      if bit.val == 0 then
        coversBit grow x v 1 && coversBit grow y w 1 && coversBit grow z w 0
      else
        coversBit grow x w 0 && coversBit grow y w 1 && coversBit grow z u 1
    | _ => false
termination_by structural a

def covers (a b : Trie) (grow : Bool) : Bool :=
  coversBit grow a b 0 && coversBit grow a b 1

theorem oneBit (a b : Trie) (grow : Bool) (bit : Bit)
    (ok : coversBit grow a b bit = true) (qs : List State) (h : mem a qs = true) :
    mem b (if grow then extend qs bit else move qs bit.val) = true := by
  have bits : ∀ i : Bit, i = 0 ∨ i = 1 := by decide
  induction a generalizing b bit qs with
  | empty => cases qs <;> simp [mem] at h
  | leaf =>
    cases qs with
    | cons => simp [mem] at h
    | nil =>
      rcases bits bit with rfl | rfl <;> cases grow <;> exact ok
  | node x y z ix iy iz =>
    cases qs with
    | nil => simp [mem] at h
    | cons q qs =>
      cases b with
      | empty | leaf => simp [coversBit] at ok
      | node u v w =>
        have states : ∀ i : State, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases bits bit with rfl | rfl
        · change (coversBit grow x v 1 && coversBit grow y w 1 &&
            coversBit grow z w 0) = true at ok
          simp only [Bool.and_eq_true] at ok
          rcases states q with rfl | rfl | rfl
          · cases grow <;> exact ix v 1 ok.1.1 qs h
          · cases grow <;> exact iy w 1 ok.1.2 qs h
          · cases grow <;> exact iz w 0 ok.2 qs h
        · change (coversBit grow x w 0 && coversBit grow y w 1 &&
            coversBit grow z u 1) = true at ok
          simp only [Bool.and_eq_true] at ok
          rcases states q with rfl | rfl | rfl
          · cases grow <;> exact ix w 0 ok.1.1 qs h
          · cases grow <;> exact iy w 1 ok.1.2 qs h
          · cases grow <;> exact iz u 1 ok.2 qs h

theorem covers_sound (a b : Trie) (grow : Bool) (ok : covers a b grow = true) :
    Covers a b grow := by
  intro qs h bit
  have both := (Bool.and_eq_true _ _).mp ok
  have bits : ∀ i : Bit, i = 0 ∨ i = 1 := by decide
  rcases bits bit with rfl | rfl
  · exact oneBit a b grow 0 both.1 qs h
  · exact oneBit a b grow 1 both.2 qs h

end SmallMachine14247.Window
