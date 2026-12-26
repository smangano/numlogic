import SmallMachineExtension1494Windows
import SmallMachine1494Gap

/-!
# Recovering the previous mark of two columns of 1494

When the bit held after a prefix is one, the trailing As in the input
prefix correspond exactly to the trailing Bs emitted by its cell.
Equal emitted prefixes therefore put the last two marks at equal
distances, or leave no previous mark on either side.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Gap

private theorem feed_snoc (p : List State) (a : State) (d : Nat) :
    feed 1494 (p ++ [a]) d =
      ((feed 1494 p d).1 ++ [next 1494 a (low (feed 1494 p d).2)],
        out 1494 a (low (feed 1494 p d).2)) := by
  induction p generalizing d with
  | nil => rfl
  | cons q p ih => simp only [List.cons_append, feed, ih]

private theorem before_marks_aux {x z n : Nat} {s : List State} {b : Bit} {i j : State}
    (hi : i ≠ 0) (hj : j ≠ 0) (u v : List State) (k : Nat)
    (hx : start 1494 x n = u.reverse ++ (List.replicate k 0 ++ i :: s))
    (hz : start 1494 z n = v.reverse ++ (List.replicate k 0 ++ j :: s))
    (h : feed 1494 u.reverse b.val = feed 1494 v.reverse b.val)
    (hb : (feed 1494 u.reverse b.val).2 = 1) :
    i = j ∨ u.reverse = v.reverse := by
  induction u generalizing v k with
  | nil =>
    cases v with
    | nil => exact Or.inr rfl
    | cons c v =>
      rw [List.reverse_cons, feed_snoc] at h
      simp [feed] at h
  | cons a u ih =>
    cases v with
    | nil =>
      rw [List.reverse_cons, feed_snoc] at h
      simp [feed] at h
    | cons c v =>
      rw [List.reverse_cons, List.reverse_cons, feed_snoc, feed_snoc,
        Prod.mk.injEq, List.append_singleton_inj] at h
      rw [List.reverse_cons, feed_snoc] at hb
      have table : ∀ (a c : State) (d e : Bit),
          next 1494 a d = next 1494 c e → out 1494 a d = out 1494 c e →
          out 1494 a d = 1 → (a = 0 ∧ c = 0 ∧ d = 1 ∧ e = 1) ∨ (a ≠ 0 ∧ c ≠ 0) := by
        decide +kernel
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hx hz
      rcases table _ _ _ _ h.1.2 h.2 hb with ⟨rfl, rfl, d, e⟩ | ⟨ha, hc⟩
      · have one (w : List State) (h1 : low (feed 1494 w b.val).2 = 1) :
            (feed 1494 w b.val).2 = 1 :=
          (Nat.mod_eq_of_lt (feed_bit 1494 w b.val b.isLt)).symm.trans (congrArg Fin.val h1)
        have eq := Prod.ext h.1.1 ((one u.reverse d).trans (one v.reverse e).symm)
        rcases ih v (k+1) hx hz eq (one u.reverse d) with same | same
        · exact Or.inl same
        · exact Or.inr (by rw [List.reverse_cons, List.reverse_cons, same])
      · have left := gap_rule hx ha hi
        have right := gap_rule hz hc hj
        refine Or.inl ?_
        rcases left with ⟨hl, il⟩ | ⟨hl, il⟩ <;> rcases right with ⟨hr, jr⟩ | ⟨hr, jr⟩
        · exact il.trans jr.symm
        · omega
        · omega
        · exact il.trans jr.symm

/-- When the same cell maps the prefixes to the same state list and
finishes holding one, the next non-A states agree unless the prefixes
themselves agree. -/
theorem same_before_marks {x z n : Nat} {p q s : List State} {b : Bit} {i j : State}
    (hi : i ≠ 0) (hj : j ≠ 0)
    (hx : start 1494 x n = p ++ i :: s) (hz : start 1494 z n = q ++ j :: s)
    (h : feed 1494 p b.val = feed 1494 q b.val) (hb : (feed 1494 p b.val).2 = 1) :
    i = j ∨ p = q := by
  simpa using before_marks_aux (x := x) (z := z) (n := n) (s := s) (b := b) hi hj
    p.reverse q.reverse 0 (by simpa using hx) (by simpa using hz)
    (by simpa using h) (by simpa using hb)

end SmallMachine1494.Extensions
