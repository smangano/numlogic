import Lean.Elab.Term
import SmallMachineGrowth

/-!
# Finite certificates for columns of a scanner

Generalize the trie representation and inclusion check from
SmallMachine14247Growth, SmallMachine14247Cover and SmallMachine14247Stacks
to the six rows supplied by the caller. The generator is untrusted. For
any depth, the proof uses just a base check, a chain of inclusions and
closure at the final level, with both choices of the incoming bit.
-/

namespace D222c
open SmallMachineSlow SmallMachineGrowth

inductive Trie where
  | empty
  | leaf
  | node (a b c : Trie)

open Trie

def mem : Trie → List State → Bool
  | leaf, [] => true
  | node a b c, q :: qs =>
    if q.val == 0 then mem a qs else if q.val == 1 then mem b qs else mem c qs
  | _, _ => false

private def child (a b d : Trie) (q : State) : Trie :=
  if q.val == 0 then a else if q.val == 1 then b else d

private theorem mem_child (a b d : Trie) (q : State) (qs : List State) :
    mem (node a b d) (q :: qs) = mem (child a b d q) qs := by
  simp only [mem, child]
  split <;> simp
  split <;> rfl

/-- A column starts a new scanner only while filling the stack. -/
def advance (c : Nat) (grow : Bool) (qs : List State) (bit : Bit) :=
  let r := feed c qs bit.val
  if grow then r.1 ++ [next c 0 (low r.2)] else r.1

private theorem low_val (b : Bit) : low b.val = b :=
  Fin.ext (Nat.mod_eq_of_lt b.isLt)

private theorem advance_cons (c : Nat) (grow : Bool) (q : State) (qs : List State)
    (bit : Bit) :
    advance c grow (q :: qs) bit =
      next c q bit :: advance c grow qs (low (out c q bit)) := by
  have hb : (low (out c q bit)).val = out c q bit := Nat.mod_mod _ _
  cases grow <;> simp [advance, feed, low_val, hb]

/-- Pass an actual subtree and a literal bit to the recursive call.
This preserves the sharing of equal subtrees during kernel reduction. -/
private def dispatch (a b d : Trie) (q : State) (bit : Bit) (f : Trie → Bit → Bool) : Bool :=
  if q.val == 0 then (if bit.val == 0 then f a 0 else f a 1)
  else if q.val == 1 then (if bit.val == 0 then f b 0 else f b 1)
  else (if bit.val == 0 then f d 0 else f d 1)

private theorem dispatch_eq (a b d : Trie) (q : State) (bit : Bit) (f : Trie → Bit → Bool) :
    dispatch a b d q bit f = f (child a b d q) bit := by
  have states : ∀ v : State, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  have bits : ∀ j : Bit, j = 0 ∨ j = 1 := by decide
  rcases states q with rfl | rfl | rfl <;> rcases bits bit with rfl | rfl <;> rfl

/-- Compare the image of a source trie to a proposed covering trie.
Each branch selects its destination and transmitted bit from the table. -/
def coversBit (c : Nat) (grow : Bool) (a b : Trie) (bit : Bit) : Bool :=
  match a with
  | empty => true
  | leaf => if grow then mem b [next c 0 bit] else mem b []
  | node x y z =>
    match b with
    | node u v w =>
      dispatch u v w (next c 0 bit) (low (out c 0 bit)) (coversBit c grow x) &&
      dispatch u v w (next c 1 bit) (low (out c 1 bit)) (coversBit c grow y) &&
      dispatch u v w (next c 2 bit) (low (out c 2 bit)) (coversBit c grow z)
    | _ => false
termination_by structural a

def covers (c : Nat) (a b : Trie) (grow : Bool) : Bool :=
  coversBit c grow a b 0 && coversBit c grow a b 1

theorem oneBit (c : Nat) (a b : Trie) (grow : Bool) (bit : Bit)
    (ok : coversBit c grow a b bit = true) (qs : List State) (h : mem a qs = true) :
    mem b (advance c grow qs bit) = true := by
  induction a generalizing b bit qs with
  | empty => cases qs <;> simp [mem] at h
  | leaf =>
    cases qs with
    | cons => simp [mem] at h
    | nil =>
      cases grow <;> simpa [advance, feed, low_val, coversBit] using ok
  | node x y z ix iy iz =>
    cases qs with
    | nil => simp [mem] at h
    | cons q qs =>
      cases b with
      | empty | leaf => simp [coversBit] at ok
      | node u v w =>
        rw [advance_cons, mem_child]
        simp only [coversBit, dispatch_eq, Bool.and_eq_true] at ok
        have states : ∀ i : State, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases states q with rfl | rfl | rfl
        · exact ix _ _ ok.1.1 qs h
        · exact iy _ _ ok.1.2 qs h
        · exact iz _ _ ok.2 qs h

private theorem covers_apply {c : Nat} {a b : Trie} {grow : Bool}
    (ok : covers c a b grow = true) (qs : List State) (h : mem a qs = true) (bit : Bit) :
    mem b (advance c grow qs bit) = true := by
  have bits : ∀ i : Bit, i = 0 ∨ i = 1 := by decide
  have both := (Bool.and_eq_true _ _).mp ok
  rcases bits bit with rfl | rfl
  · exact oneBit c a b grow 0 both.1 qs h
  · exact oneBit c a b grow 1 both.2 qs h

/-- The first m bits grow the scanner column. Each further bit stays
in the same finite cover, irrespective of the input length. -/
theorem membership (c x n m : Nat) (_hn : m ≤ n) (_hm : 0 < m) (tree : Nat → Trie)
    (base : tree 0 = .leaf)
    (grow : ∀ i : Fin m, covers c (tree i.val) (tree (i.val+1)) true = true)
    (closed : covers c (tree m) (tree m) false = true) :
    mem (tree m) (split c (n-m) (start c x m) (x/2^m)).1 = true := by
  have starts (j : Nat) (hj : j ≤ m) : mem (tree j) (start c x j) = true := by
    induction j with
    | zero => rw [base]; rfl
    | succ j ih =>
      exact covers_apply (grow ⟨j, hj⟩) _ (ih (by omega)) (low (x/2^j))
  have rest (k : Nat) (qs : List State) (v : Nat) (hq : mem (tree m) qs = true) :
      mem (tree m) (split c k qs v).1 = true := by
    induction k generalizing v qs with
    | zero => exact hq
    | succ k ih =>
      exact ih _ (v/2) (covers_apply closed qs hq (low v))
  exact rest _ _ _ (starts m (by omega))

namespace Generate

/-- The arguments always represent sets of lists of equal length. -/
private def union : Trie → Trie → Trie
  | empty, t => t
  | s, empty => s
  | node a b c, node d e f => node (union a d) (union b e) (union c f)
  | _, _ => leaf

private def diff : Trie → Trie → Trie
  | empty, _ => empty
  | s, empty => s
  | node a b c, node d e f =>
    match diff a d, diff b e, diff c f with
    | empty, empty, empty => empty
    | x, y, z => node x y z
  | _, _ => empty

/-- Place a subtree under the new state at the head of the column. -/
private def push (q : State) (s : Trie) : Trie :=
  if q.val == 0 then node s empty empty
  else if q.val == 1 then node empty s empty
  else node empty empty s

def image (c : Nat) (grow : Bool) : Trie → Bit → Trie
  | empty, _ => empty
  | leaf, bit => if grow then push (next c 0 bit) leaf else leaf
  | node x y z, bit =>
    union (push (next c 0 bit) (image c grow x (low (out c 0 bit))))
      (union (push (next c 1 bit) (image c grow y (low (out c 1 bit))))
        (push (next c 2 bit) (image c grow z (low (out c 2 bit)))))

private def both (c : Nat) (grow : Bool) (s : Trie) :=
  union (image c grow s 0) (image c grow s 1)

/-- Levels zero through m−1 cover the growing stack. Only the final
level requires closure under moves that preserve the number of states. -/
def generate (c m : Nat) : List Trie := Id.run do
  let mut levels := []
  let mut seen := leaf
  for _ in [:m] do
    levels := seen :: levels
    seen := both c true seen
  let mut fresh := seen
  for _ in [:3^m] do
    fresh := diff (both c false fresh) seen
    if let empty := fresh then break
    seen := union fresh seen
  return (seen :: levels).reverse

def quoteTrie : Trie → Lean.Expr
  | empty => Lean.mkConst ``Trie.empty
  | leaf => Lean.mkConst ``Trie.leaf
  | node a b c =>
    Lean.mkApp3 (Lean.mkConst ``Trie.node) (quoteTrie a) (quoteTrie b) (quoteTrie c)

elab "columnTries " c:num m:num : term => do
  let ts := generate c.getNat m.getNat
  return Lean.ShareCommon.shareCommon (← Lean.Meta.mkListLit (Lean.mkConst ``Trie) (ts.map quoteTrie))

end Generate
end D222c
