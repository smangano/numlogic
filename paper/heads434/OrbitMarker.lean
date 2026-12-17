import TailCounter

/-!
# Removing an arbitrary prefix through the last pair of zeros

Words are read low bit first. The flag records the preceding input digit,
even when the stored suffix is empty. In particular a run of three zeros
resets the suffix on each of its last two digits.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineRank.TailCounter SmallMachineU.EnvelopeLower

def scan (s : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  (b, if s.1 || b then s.2 ++ [b] else [])

/-- Suffix after the last 00, with the whole word retained if none occurs. -/
def strip (w : List Bool) : List Bool :=
  (w.foldl scan (true, [])).2

private lemma reset (s : Bool × List Bool) :
    [false,false].foldl scan s = (false,[]) := rfl

lemma scan_ones {n : ℕ} (hn : 0 < n) (prev : Bool) (p : List Bool) :
    (List.replicate n true).foldl scan (prev,p) = (true,p ++ List.replicate n true) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n generalizing prev p with
    | zero => simp [scan]
    | succ n ih =>
      rw [List.replicate_succ,List.foldl_cons]
      have step : scan (prev,p) true = (true,p ++ [true]) := by simp [scan]
      rw [step,ih _ _ (Nat.succ_pos _), List.append_assoc, List.singleton_append]

private lemma preserved {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (blocks n r).foldl scan (false,[]) = (false,blocks n r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [blocks,List.foldl_append,List.foldl_append,ih,scan_ones hn]
    rfl

/-- No further marker occurs in these blocks, including at their boundaries. -/
theorem strip_blocks {n : ℕ} (hn : 0 < n) (z : List Bool) (r b : ℕ) :
    strip (z ++ ([false,false] ++ blocks n r ++ List.replicate b true)) =
      blocks n r ++ List.replicate b true := by
  unfold strip
  rw [List.foldl_append,List.foldl_append,List.foldl_append,reset,preserved hn]
  cases b with
  | zero => simp
  | succ b => rw [scan_ones (Nat.succ_pos _)]

/-- Apply the three-valued order to the two retained suffixes. -/
def marked (n : ℕ) : Rel := fun x y =>
  wordCmp n (strip (bits x)) (strip (bits y))

theorem marked_transitive (n : ℕ) : Trans (marked n) := by
  intro x y z _ _ _ hxy hyz
  refine ⟨hxy.1,Or.inl ?_⟩
  intro hz
  have bound : score n (strip (bits x)) ≤ 2 := by
    unfold score
    split_ifs <;> decide
  have bot : 0 < score n (strip (bits z)) := by
    unfold score
    rw [ite_eq_left hz]
    split <;> decide
  have first := decreases hxy
  have second := decreases hyz
  omega

theorem marked_wellFounded (n : ℕ) : WellFounded (Edge (marked n)) := by
  apply Subrelation.wf _ (InvImage.wf (fun x => score n (strip (bits x))) Nat.lt_wfRel.wf)
  exact fun {_ _} h => decreases h.2.2

/-- The low digits z are arbitrary. The same comparison works for all such z. -/
theorem marked_pair {n e x y : ℕ} {z : List Bool} (hn : 0 < n) (he : 0 < e)
    (div : n+1 ∣ e)
    (bx : bits x = z ++ ([false,false] ++ blocks n n ++ List.replicate (height n) true))
    (by' : bits y = z ++ ([false,false] ++ blocks n n ++ List.replicate (height n+e) true)) :
    marked n x y := by
  unfold marked
  rw [bx,by',strip_blocks hn,strip_blocks hn]
  exact ⟨count_blocks _ _ _,Or.inr ⟨n,_,rfl,terminal_blocks _ _ _,allowed_offset n e he div⟩⟩

end SmallMachineRank.OrbitMarker
