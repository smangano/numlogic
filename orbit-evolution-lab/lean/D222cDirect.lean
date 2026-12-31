import D222cCore
import D222cTrie

/-!
# D2.22c · Direct width comparison

This control looks only at the final iterate. The first m columns start
the scans and every later column stays inside the same cover. Only the
value left on zero input at the end of the column needs to be bounded.
-/

namespace D222c
open SmallMachineSlow SmallMachineGrowth Trie

private def within (c m : Nat) : Trie → Nat → Bool
  | empty, _ => true
  | leaf, z => decide (z < 2^m)
  | node x y w, z =>
    within c m x (scan c 0 z) &&
    within c m y (scan c 1 z) &&
    within c m w (scan c 2 z)

/-- Move the final cover through m columns of zero padding. At the last
column no residual may be positive. The inclusions are allowed to be strict. -/
def bounded (c m : Nat) (tree : Nat → Trie) : Bool :=
  (decide (∀ i : Fin m, coversBit c false (tree (m+i.val)) (tree (m+i.val+1)) 0 = true))
    && within c 0 (tree (m+m)) 0

private theorem within_sound (c m : Nat) (t : Trie) (z : Nat) (qs : List State)
    (h : mem t qs = true) (ok : within c m t z = true) : stack c qs z < 2^m := by
  induction t generalizing qs z with
  | empty => cases qs <;> simp [mem] at h
  | leaf =>
    cases qs with
    | nil => exact of_decide_eq_true ok
    | cons => simp [mem] at h
  | node x y w ix iy iw =>
    cases qs with
    | nil => simp [mem] at h
    | cons q qs =>
      rw [within, Bool.and_eq_true, Bool.and_eq_true] at ok
      rw [stack]
      have states : ∀ v : State, v = 0 ∨ v = 1 ∨ v = 2 := by decide
      rcases states q with rfl | rfl | rfl
      · exact ix _ qs h ok.1.1
      · exact iy _ qs h ok.1.2
      · exact iw _ qs h ok.2

private theorem cut_length (c x n m : Nat) : (cut c x n m).length = m := by
  have len (qs : List State) (b : Nat) : (feed c qs b).1.length = qs.length := by
    induction qs generalizing b with
    | nil => rfl
    | cons q qs ih => simp only [feed, List.length_cons, ih]
  have first (j : Nat) : (start c x j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [start, List.length_append, len, List.length_singleton, ih]
  have rest (j : Nat) (qs : List State) (b : Nat) :
      (split c j qs b).1.length = qs.length := by
    induction j generalizing b qs with
    | zero => rfl
    | succ j ih => rw [split, ih, len]
  rw [cut, rest, first]

theorem direct {c : Nat} (hf : Flushes c) (m : Nat) (pos : 0 < m) (tree : Nat → Trie)
    (base : tree 0 = .leaf)
    (grow : ∀ i : Fin m, covers c (tree i.val) (tree (i.val+1)) true = true)
    (closed : covers c (tree m) (tree m) false = true)
    (ok : bounded c m tree = true) (x n : Nat) (hn : m ≤ n) (hx : x < 2^n) :
    run c x m < 2^n := by
  apply (cut_iff hf hx (Nat.le_refl m) hn 0).mpr
  rw [List.take_of_length_le (by rw [cut_length]; exact Nat.le_refl _)]
  have both := (Bool.and_eq_true _ _).mp ok
  have drains := of_decide_eq_true both.1
  have tail (k : Nat) (hk : k ≤ m) (qs : List State) (h : mem (tree (m+m-k)) qs = true) :
      stack c qs 0 < 2^k := by
    induction k generalizing qs with
    | zero => exact within_sound c 0 _ 0 qs h both.2
    | succ k ih =>
      have step : coversBit c false (tree (m+m-(k+1))) (tree (m+m-k)) 0 = true := by
        have z := drains ⟨m-(k+1), by omega⟩
        change coversBit c false (tree (m+(m-(k+1)))) (tree (m+(m-(k+1))+1)) 0 = true at z
        rwa [show m+(m-(k+1)) = m+m-(k+1) by omega,
          show m+m-(k+1)+1 = m+m-k by omega] at z
      have half : stack c (feed c qs 0).1 0 < 2^k := by
        exact ih (by omega) _ (oneBit _ _ _ _ _ step qs h)
      have bit := feed_bit c qs 0 (by decide)
      rw [stack_step hf, Nat.pow_succ, Nat.zero_mod, Nat.zero_div]
      omega
  have bound := tail m (Nat.le_refl _)
  rw [Nat.add_sub_cancel] at bound
  exact bound _ (membership c x n m hn pos tree base grow closed)

namespace Generate

private def tables (c m : Nat) : List Trie := Id.run do
  let mut ts := (generate c m).reverse
  let mut s := ts.headD empty
  for _ in [:m] do
    s := image c false s 0
    ts := s :: ts
  return ts.reverse

elab "directTries " c:num m:num : term => do
  let ts := tables c.getNat m.getNat
  return Lean.ShareCommon.shareCommon (← Lean.Meta.mkListLit (Lean.mkConst ``Trie) (ts.map quoteTrie))

end Generate

end D222c
namespace D222c
open SmallMachineSlow SmallMachinePump
/-- The direct control can discard the middle premises. This direction
is intentionally absent from the learner and the simultaneous verifier. -/
theorem by_return {c m : Nat}
    (back : ∀ x n, m ≤ n → x < 2^n → run c x m < 2^n)
    (x n : Nat) (hn : m ≤ n) (pre : Holds c x n (List.replicate m (some 0))) :
    Holds c (tick c x) n (List.replicate m (some 0)) := by
  rw [consecutive] at pre ⊢
  intro i hi
  have shift : run c (tick c x) i = run c x (i+1) := by
    rw [Nat.add_comm i, run_add]; rfl
  rw [shift]
  by_cases last : i+1 = m
  · rw [last]
    exact back x n hn (pre 0 (by omega))
  exact pre _ (by omega)
end D222c
