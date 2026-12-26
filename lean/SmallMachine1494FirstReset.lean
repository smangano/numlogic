import SmallMachine1494Stream

/-!
# The first forward reset for the 1494 decoder

Row 1 is the one input row for which recurrence alone only supplies
single zeros. A finite check of the first twelve diagonals forces
a pair of zeros at indices 8 and 9, even without recurrence.
-/

namespace SmallMachine1494FirstReset
open SmallMachineSlow SmallMachine1494Productive SmallMachine1494RecordTree
open SmallMachine1494Stream

/-- Invert the extension equation using the necessary gap rule. -/
private def children (u : Word) : List Word := pre 0 none (0 :: u)

private def level : Nat → List Word
  | 0 => [[1]]
  | n+1 => (level n).flatMap children

private theorem child_mem {w : Nat → Word} (h : Chain w) (n : Nat) :
    w (n+1) ∈ children (w n) := by
  unfold children
  rw [← h.edge]
  exact pre_complete 0 none _ (valid (h.nodes (n+1)).1)

private theorem level_mem {w : Nat → Word} (h : Chain w) (n : Nat) :
    w n ∈ level n := by
  induction n with
  | zero => simp [level,h.start]
  | succ n ih => exact List.mem_flatMap.mpr ⟨_,ih,child_mem h n⟩

/-- At depths 10 and 11 the penultimate scanner emits zero both times,
or all candidates at depth 12 fail the bounded reachability test. -/
private theorem check :
    (level 9).all (fun u => (children u).all (fun v =>
      (emitted u.dropLast == 0 && emitted v.dropLast == 0) ||
      (children v).all (blocked 5))) = true := by
  decide +kernel

theorem at_eight {x : Rows} {q : Labels} (s : Stream x q) :
    x 1 8 = 0 ∧ x 1 9 = 0 := by
  have a := List.all_eq_true.mp check _ (level_mem s.chain 9)
  have b := List.all_eq_true.mp a _ (child_mem s.chain 9)
  rcases Bool.or_eq_true_iff.mp b with yes | no
  · have e (n : Nat) : emitted (assemble q 0 (n+1)).dropLast = x 1 n := by
      rw [assemble,List.dropLast_concat,s.read]
    rw [e 8,e 9] at yes
    simpa using yes
  · have bad := List.all_eq_true.mp no _ (child_mem s.chain 10)
    rw [possible _ (s.chain.nodes 11).1 5] at bad
    contradiction

theorem pair {x : Rows} {q : Labels} (s : Stream x q) :
    ∃ n, x 1 n = 0 ∧ x 1 (n+1) = 0 :=
  ⟨8,at_eight s⟩

end SmallMachine1494FirstReset
