import SmallMachine1494SymbolicFilters
import SmallMachine1494SymbolicPatterns

/-!
# No five pairwise incompatible cuts in the eight top words

Check both orders of each splice against the depth-six filter. For this
test a cut is represented by the state after the prefix and the suffix.
The search permits repeated choices and tries the cuts in every order.
At each step only candidates conflicting with all earlier choices remain.
This concerns pairwise conflicts only.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

private abbrev Cut := Nat × List Tag

private def cuts (w : List Tag) : List Cut :=
  (List.range (w.length + 1)).map fun i => (run6 0 (w.take i), w.drop i)

private theorem mem_cuts {u v : List Tag} (h : u ++ v ∈ tops) :
    (run6 0 u, v) ∈ tops.flatMap cuts := by
  refine List.mem_flatMap.mpr ⟨u ++ v, h, ?_⟩
  unfold cuts
  refine List.mem_map.mpr ⟨u.length, List.mem_range.mpr ?_, ?_⟩
  · rw [List.length_append]; omega
  · rw [List.take_left, List.drop_left]

private def conflict (a b : Cut) : Bool :=
  run6 a.1 b.2 == 11 || run6 b.1 a.2 == 11

private def search : Nat → List Cut → Bool
  | 0, _ => true
  | n + 1, cs => cs.any fun a => search n (cs.filter (conflict a))

private theorem search_complete (n : Nat) (cs : List Cut) (c : Fin n → Cut)
    (mem : ∀ i, c i ∈ cs)
    (cross : ∀ i j, i ≠ j → conflict (c i) (c j) = true) :
    search n cs = true := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    rw [search, List.any_eq_true]
    refine ⟨c 0, mem 0, ih _ (fun i => c i.succ) ?_ ?_⟩
    · intro i
      exact List.mem_filter.mpr ⟨mem _, cross _ _ (Fin.succ_ne_zero i).symm⟩
    · intro i j h
      exact cross _ _ (fun eq => h (Fin.succ_inj.mp eq))

private theorem checked : search 5 (tops.flatMap cuts) = false := by
  decide +kernel

/-- Even allowing both terminal cuts in each word, there is no set
of five cuts for which every pair fails a splice in at least one order. -/
theorem no_five (u v : Fin 5 → List Tag) (mem : ∀ i, u i ++ v i ∈ tops)
    (cross : ∀ i j, i ≠ j →
      run6 0 (u i ++ v j) = 11 ∨ run6 0 (u j ++ v i) = 11) : False := by
  have yes := search_complete 5 (tops.flatMap cuts) (fun i => (run6 0 (u i), v i))
    (fun i => mem_cuts (mem i)) (by
      intro i j h
      simpa only [conflict, Bool.or_eq_true, beq_iff_eq, run6_append] using cross i j h)
  rw [checked] at yes
  contradiction

end SmallMachine1494Symbolic
