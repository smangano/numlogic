import SmallMachine1494SymbolicPrefix

/-!
# Two distinct equal-length loops give exponentially many words

This is the elementary counting direction of the regular-language
growth dichotomy. Fix a path to the live state and an accepting
continuation. Each intervening block can then be chosen independently.
The statement here concerns accepted words, including fictitious ones.
-/

namespace SmallMachine1494Symbolic.Recognizer
open SmallMachine1494Lift

/-- Two distinguishable return words of the same length produce at
least 2^k accepted words of length A+B*k for every k. -/
theorem exponential_of_loops {m : Nat} (D : Recognizer m) {q : Fin m}
    (reach : D.reachable q) (live : D.live q) {u v : List Tag}
    (loopU : D.run q u = q) (loopV : D.run q v = q)
    (len : u.length = v.length) (ne : u ≠ v) :
    ∃ A B : Nat, 0 < B ∧ ∀ k : Nat, ∃ f : Fin (2^k) → List Tag,
      Function.Injective f ∧ ∀ i, (f i).length = A + B*k ∧ D.accepts (f i) := by
  have pos : 0 < u.length := by
    apply Nat.pos_of_ne_zero
    intro h
    exact ne ((List.length_eq_zero_iff.mp h).trans
      (List.length_eq_zero_iff.mp (len.symm.trans h)).symm)
  have blocks (k : Nat) : ∃ g : Fin (2^k) → List Tag,
      Function.Injective g ∧ ∀ i, (g i).length = u.length*k ∧ D.run q (g i) = q := by
    induction k with
    | zero =>
      refine ⟨fun _ => [], ?_, fun _ => ⟨by simp, rfl⟩⟩
      intro i j _
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact Fin.ext (by omega)
    | succ k ih =>
      obtain ⟨g, unique, loop⟩ := ih
      let bit (i : Fin (2^(k+1))) := if i.val % 2 = 0 then u else v
      let rest (i : Fin (2^(k+1))) : Fin (2^k) :=
        ⟨i.val / 2, by
          have h : i.val < 2^k * 2 := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 2 k)
          omega⟩
      have sameLength (i) : (bit i).length = u.length := by
        unfold bit
        split
        · rfl
        · exact len.symm
      refine ⟨fun i => bit i ++ g (rest i), ?_, ?_⟩
      · intro i j eq
        obtain ⟨head, tail⟩ := List.append_inj eq ((sameLength i).trans (sameLength j).symm)
        have quot : i.val / 2 = j.val / 2 := congrArg Fin.val (unique tail)
        apply Fin.ext
        unfold bit at head
        split at head <;> split at head
        · omega
        · exact False.elim (ne head)
        · exact False.elim (ne head.symm)
        · omega
      · intro i
        have back : D.run q (bit i) = q := by
          unfold bit
          split
          · exact loopU
          · exact loopV
        obtain ⟨size, run⟩ := loop (rest i)
        exact ⟨by rw [List.length_append, sameLength, size, Nat.mul_succ, Nat.add_comm],
          by rw [run_append, back, run]⟩
  obtain ⟨a, ha⟩ := reach
  obtain ⟨b, hb⟩ := live
  refine ⟨a.length + b.length, u.length, pos, ?_⟩
  intro k
  obtain ⟨g, unique, loop⟩ := blocks k
  refine ⟨fun i => a ++ g i ++ b, ?_, ?_⟩
  · intro i j eq
    exact unique (List.append_cancel_left (List.append_cancel_right eq))
  · intro i
    obtain ⟨size, run⟩ := loop i
    refine ⟨?_, ?_⟩
    · rw [List.length_append, List.length_append, size]
      omega
    · rw [accepts, run_append, run_append, ha, run]
      exact hb

end SmallMachine1494Symbolic.Recognizer
