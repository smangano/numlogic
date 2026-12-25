import Lean.Elab.Term
import SmallMachine14247Growth

/-!
# Finite data for the 21- and 22-tick certificates of scanner 14247

These functions only generate candidates. The checker proves the initial
inclusions, closure and tail bound from the resulting literal trees.
A node's three children correspond to scanner states A, B and C in order.
-/

namespace SmallMachine14247.Window
open Column (Trie)
open Column.Trie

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

/-- Pass one bit through a set of lists. When starting a new scanner,
the last bit goes through state A and its emission is discarded. -/
private def image (grow : Bool) : Trie → Bool → Trie
  | empty, _ => empty
  | leaf, bit =>
    if grow then
      if bit then node empty empty leaf else node empty leaf empty
    else leaf
  | node a b c, false =>
    node empty (image grow a true) (union (image grow b true) (image grow c false))
  | node a b c, true =>
    node (image grow c true) empty (union (image grow a false) (image grow b true))

private def both (grow : Bool) (s : Trie) := union (image grow s false) (image grow s true)

/-- Levels 1 through m−1 of the growing stack, then one set covering
the last level and every subsequent column. -/
private def generate (m : Nat) : List Trie × Trie := Id.run do
  let mut levels := []
  let mut s := leaf
  for _ in [1:m] do
    s := both true s
    levels := s :: levels
  let mut fresh := both true s
  let mut seen := fresh
  -- At most 3^m distinct lists. Incomplete closure would fail the proof.
  for _ in [:3^m] do
    fresh := diff (both false fresh) seen
    if let empty := fresh then break
    seen := union fresh seen
  return (levels.reverse, seen)

private def drain (s : Trie) : List Trie := Id.run do
  let mut levels := []
  let mut t := s
  for _ in [:20] do
    t := image false t false
    levels := t :: levels
  return levels.reverse

private def quoteTrie : Trie → Lean.Expr
  | empty => Lean.mkConst ``Trie.empty
  | leaf => Lean.mkConst ``Trie.leaf
  | node a b c =>
    Lean.mkApp3 (Lean.mkConst ``Trie.node) (quoteTrie a) (quoteTrie b) (quoteTrie c)

elab "windowTables " m:num : term => do
  let (levels, s) := generate m.getNat
  let ts := leaf :: (levels ++ s :: drain s)
  return Lean.ShareCommon.shareCommon (← Lean.Meta.mkListLit (Lean.mkConst ``Trie) (ts.map quoteTrie))

end Generate

/- In each list of literal tries, layer m is closed under either input.
The next twenty layers consume the zero tail. Equal subtrees are shared. -/
set_option maxHeartbeats 0 in
noncomputable def tables : List Trie := windowTables 21

set_option maxHeartbeats 0 in
noncomputable def tables22 : List Trie := windowTables 22

noncomputable def layer (i : Nat) : Trie := tables[i]?.getD empty

noncomputable def layer22 (i : Nat) : Trie := tables22[i]?.getD empty

noncomputable def invariant : Trie := layer 21

end SmallMachine14247.Window
