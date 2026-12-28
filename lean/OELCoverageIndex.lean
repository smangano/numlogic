import OELCoverage

/-!
# Indexed membership for one-tick coverage

A balanced tree lets each closure check follow one branch per level.
An unordered or incomplete tree can miss a row, but every successful
lookup still witnesses ordinary list membership and sufficient credit.
-/

namespace OELCoverage
open SmallMachineSlow

inductive Index (n : Nat) where
  | nil
  | node (left : Index n) (r : Row n) (right : Index n)

variable {n : Nat}

def Index.rows : Index n → List (Row n)
  | .nil => []
  | .node l r t => l.rows ++ (r :: t.rows)

def Key.code (k : Key n) : Nat :=
  ((k.q.val * n + k.u.val) * n + k.v.val) * 2 + k.empty.toNat

/-- The code only directs the search. A hit checks the actual key. -/
def Index.lookup (tree : Index n) (k : Key n) (d : Int) : Bool :=
  match tree with
  | .nil => false
  | .node l r t =>
    if r.1 = k then decide (d ≤ r.2)
    else if k.code < r.1.code then l.lookup k d else t.lookup k d

theorem Index.admits {tree : Index n} {k : Key n} {d : Int}
    (h : tree.lookup k d = true) : Admits tree.rows k d := by
  induction tree with
  | nil => contradiction
  | node l r t left right =>
    rw [lookup] at h
    rw [rows]
    split at h
    · next eq =>
        exact ⟨r, List.mem_append_right _ (List.mem_cons.mpr (.inl rfl)),
          eq, of_decide_eq_true h⟩
    · split at h
      · obtain ⟨s, hs, rest⟩ := left h
        exact ⟨s, List.mem_append_left _ hs, rest⟩
      · obtain ⟨s, hs, rest⟩ := right h
        exact ⟨s, List.mem_append_right _ (List.mem_cons.mpr (.inr hs)), rest⟩

def Indexed (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (tree : Index n) (w : Nat) : Prop :=
  Flushes c ∧ G (last R R.root w) = true ∧ Holds c R G E 0 ∧ Holds c R G E 1 ∧
  (∀ b e, tree.lookup (first c R b e) (-R.pay R.root b) = true) ∧
  ∀ r ∈ tree.rows, Terminal c R G E r ∧
    ∀ b e, Compatible c r.1 b e →
      tree.lookup (step c R r.1 b e) (r.2 + delta c R r.1 b) = true

instance (c : Nat) (R : Reader n) (G : Fin n → Bool) (E : Graph)
    (tree : Index n) (w : Nat) : Decidable (Indexed c R G E tree w) := by
  unfold Indexed
  infer_instance

theorem Indexed.checked {c w : Nat} {R : Reader n} {G : Fin n → Bool} {E : Graph}
    {tree : Index n} (h : Indexed c R G E tree w) : Checked c R G E tree.rows w := by
  obtain ⟨hf, hw, h0, h1, starts, all⟩ := h
  refine ⟨hf, hw, h0, h1, fun b e => Index.admits (starts b e), ?_⟩
  intro r hr
  obtain ⟨term, steps⟩ := all r hr
  exact ⟨term, fun b e hc => Index.admits (steps b e hc)⟩

/-- Even a matching key fails if its signed credit is too small. -/
example : let tree : Index 1 := .node .nil (⟨0, 0, 0, true⟩, -2) .nil
    tree.lookup ⟨0, 0, 0, true⟩ (-1) = false ∧
    tree.lookup ⟨0, 0, 0, false⟩ (-2) = false := by decide +kernel

end OELCoverage
