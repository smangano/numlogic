import SmallMachine1494Boundary
import SmallMachine1494Gap

/-!
# Exponential merging on 1494

A column consists of the scanner states entering the first position above
the input, in tick order. Its last state is always A. Two equal columns
determine identical futures from tick n, even with a common higher input.

Claude's four-cell refinement of the nine-tick block test uses a deterministic
automaton on emitted states. Count paths with their endpoint weights. Charging
the last three letters separately gives a bound of (18/5) (1763/1000)^n.
All comparisons here are inequalities of natural numbers.
-/

namespace SmallMachine1494
open SmallMachineSlow SmallMachineGrowth

/-- Each letter has a unique edge. Node 29 represents the empty subset. -/
private def paths : Nat → Node → List (List State)
  | 0, s => if s = 29 then [] else [[]]
  | m+1, s =>
    (paths m (edge s 0)).map (0 :: ·) ++
    (paths m (edge s 1)).map (1 :: ·) ++
    (paths m (edge s 2)).map (2 :: ·)

private theorem paths_cover (m : Nat) (s : Node) (w : List State)
    (len : w.length = m) (live : w.foldl edge s ≠ 29) : w ∈ paths m s := by
  induction w generalizing m s with
  | nil => subst m; change s ≠ 29 at live; simp [paths, live]
  | cons a w ih =>
    subst m
    have h := ih w.length (edge s a) rfl live
    rw [List.length_cons, paths]
    rcases (by decide +kernel : ∀ b : State, b = 0 ∨ b = 1 ∨ b = 2) a with rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
    · exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- Count paths without storing the words. -/
def pathCount : Nat → Node → Nat
  | 0, s => if s = 29 then 0 else 1
  | m+1, s => pathCount m (edge s 0) + pathCount m (edge s 1) + pathCount m (edge s 2)

private theorem paths_length (m : Nat) (s : Node) :
    (paths m s).length = pathCount m s := by
  induction m generalizing s with
  | zero => by_cases h : s = 29 <;> simp [paths, pathCount, h]
  | succ m ih => simp only [paths, pathCount, List.length_append, List.length_map, ih]

/-- Check the original nine-tick count on the covering graph. -/
theorem nine_ticks : pathCount 9 0 = 465 := by decide +kernel

theorem path_bound (m : Nat) (s : Node) :
    pathCount m s * scale * 1000^m ≤ weight s * 1763^m := by
  induction m generalizing s with
  | zero =>
    by_cases h : s = 29
    · simp [pathCount, h]
    · simpa [pathCount, h] using weight_min s h
  | succ m ih =>
    let total := weight (edge s 0) + weight (edge s 1) + weight (edge s 2)
    have add : pathCount (m+1) s * scale * 1000^m ≤ total * 1763^m := by
      simp only [pathCount, total, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (ih _) (ih _)) (ih _)
    calc
      _ = 1000 * (pathCount (m+1) s * scale * 1000^m) := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ 1000 * (total * 1763^m) := Nat.mul_le_mul_left _ add
      _ = 1000 * total * 1763^m := (Nat.mul_assoc ..).symm
      _ ≤ 1763 * weight s * 1763^m := Nat.mul_le_mul_right _ (weight_step s)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Attach the four possible endings to the long part of each path. -/
private def finish (ws : List (List State)) :=
  ws.flatMap fun u => Boundary.tails.map (u ++ ·)

private theorem finish_length (ws : List (List State)) :
    (finish ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    unfold finish at *
    rw [List.flatMap_cons, List.length_append, List.length_map, Boundary.tails_length,
      ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem finish_bound (m : Nat) :
    5 * (finish (paths m 0)).length * 1000^(m+3) ≤ 18 * 1763^(m+3) := by
  rw [finish_length, paths_length, Nat.pow_add, Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  calc
    _ = (5 * 4 * 1000^3) * (pathCount m 0 * scale * 1000^m) := by ac_rfl
    _ ≤ (5 * 4 * 1000^3) * (weight 0 * 1763^m) := Nat.mul_le_mul_left _ (path_bound m 0)
    _ = (5 * 4 * weight 0 * 1000^3) * 1763^m := by ac_rfl
    _ ≤ (18 * scale * 1763^3) * 1763^m := Nat.mul_le_mul_right _ weight_start
    _ = _ := by ac_rfl

/-- We omit the final, constant A when counting words. -/
theorem column_cover (n : Nat) :
    ∃ ws : List (List State), 5 * ws.length * 1000^n ≤ 18 * 1763^n ∧
      ∀ x < 2^n, start 1494 x n ∈ ws := by
  by_cases small : n < 3
  · refine ⟨(List.range (2^n)).map (fun x => start 1494 x n), ?_, ?_⟩
    · rw [List.length_map, List.length_range]
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
    · exact fun x hx => List.mem_map_of_mem (List.mem_range.mpr hx)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨finish (paths m 0), finish_bound m, ?_⟩
  intro x _
  obtain ⟨w, a, b, c, d, v, len, hv, eq⟩ := Boundary.split_column x m
  have ok := paths_cover m 0 (through (through (through (through w a) b) c) d)
    (by simp only [Boundary.through_length, len]) (strip_live w a b c d)
  rw [eq]
  exact List.mem_flatMap.mpr ⟨_, ok, List.mem_map_of_mem hv⟩

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], eraseDups_nodup _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The covering list need not itself be duplicate-free. -/
private theorem size_le {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (distinct : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp distinct
    have ha : a ∈ ys := sub List.mem_cons_self
    have tail : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => absent (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have count := ih nd tail
    rw [List.length_erase_of_mem ha] at count
    have := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- Distinct column words of exactly n-bit positive inputs, counted once
each even if many inputs give the same word. For n = 0 the range is empty
after filtering. -/
def C (n : Nat) : Nat :=
  let inputs := (List.range (2^n)).filter (fun x => decide (2^(n-1) ≤ x))
  (inputs.map (fun x => start 1494 x n)).eraseDups.length

/-- C(n) ≤ 3.6 · 1.763^n. -/
theorem merging (n : Nat) : 5 * C n * 1000^n ≤ 18 * 1763^n := by
  obtain ⟨ws, hsize, covers⟩ := column_cover n
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5
    (size_le (eraseDups_nodup _) ?_))) hsize
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hw)
  exact covers x (List.mem_range.mp (List.mem_filter.mp hx).1)

/-- The estimate beats counting all 2^(n-1) inputs from width 16 on. -/
theorem strict_saving {n : Nat} (hn : 16 ≤ n) : C n < 2^(n-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 16 + k := ⟨n-16, by omega⟩
  have small : 18 * 1763^16 < 5 * 2^15 * 1000^16 := by decide +kernel
  have compare : 18 * 1763^(16+k) < 5 * 2^(16+k-1) * 1000^(16+k) := by
    rw [show 16+k-1 = 15+k by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    calc
      _ = 18 * 1763^16 * 1763^k := (Nat.mul_assoc ..).symm
      _ < 5 * 2^15 * 1000^16 * 1763^k :=
        Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
      _ ≤ 5 * 2^15 * 1000^16 * (2*1000)^k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (merging _) compare))

private theorem at_cut (n x y : Nat) (hx : x < 2^n) :
    run 1494 (x + 2^n*y) n = stack 1494 (start 1494 x n) y := by
  simpa only [Nat.div_eq_of_lt hx, Nat.zero_add] using
    start_eq (c := 1494) (by decide +kernel) x y n

/-- Equal columns give equal rows from tick n onward. The common high
part of the two initial inputs can be arbitrary. -/
theorem same_future {n x z : Nat} (hx : x < 2^n) (hz : z < 2^n)
    (same : start 1494 x n = start 1494 z n) (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) := by
  rw [SmallMachinePump.run_add, SmallMachinePump.run_add, at_cut n x y hx,
    at_cut n z y hz, same]

open SmallMachine1494Gap (marked start_eq_of_marks)

/-- The gap rule reduces the column comparison to the marked positions
and the first mark, even with arbitrary shared higher bits. -/
theorem same_future_of_marks {n x z : Nat} (hx : x < 2^n) (hz : z < 2^n)
    (mask : (start 1494 x n).map marked = (start 1494 z n).map marked)
    (first : (start 1494 x n).find? marked = (start 1494 z n).find? marked)
    (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) :=
  same_future hx hz (start_eq_of_marks mask first) y t

/-- The three-bit example in the note. Both columns read BBBA. -/
example (y t : Nat) : run 1494 (4 + 8*y) (3+t) = run 1494 (7 + 8*y) (3+t) :=
  same_future (n := 3) (x := 4) (z := 7) (by decide) (by decide) (by decide +kernel) y t

example : C 3 = 2 := by decide +kernel

/-- The same bound covers every distinct resulting row, including
inputs with leading zeros. No assumption about the size of each class. -/
theorem rows_bound (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (reachable : ∀ y ∈ xs, ∃ x < 2^n, run 1494 x n = y) :
    5 * xs.length * 1000^n ≤ 18 * 1763^n := by
  obtain ⟨ws, bound, covers⟩ := column_cover n
  have sub : xs ⊆ ws.map (fun w => stack 1494 w 0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := reachable y hy
    refine List.mem_map.mpr ⟨_, covers x hx, ?_⟩
    simpa using (at_cut n x 0 hx).symm
  have le := size_le nd sub
  rw [List.length_map] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 le)) bound

/-- Every row on a cycle confined to n bits has an n-bit ancestor
exactly n ticks earlier, even when n exceeds its least period. -/
theorem periodic_rows_bound (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (periodic : ∀ y ∈ xs, ∃ p > 0, run 1494 y p = y)
    (confined : ∀ y ∈ xs, ∀ t, run 1494 y t < 2^n) :
    5 * xs.length * 1000^n ≤ 18 * 1763^n := by
  apply rows_bound n xs nd
  intro y hy
  obtain ⟨p, hp, ret⟩ := periodic y hy
  have repeat_at (k : Nat) : run 1494 y (k*p) = y := by
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [Nat.succ_mul, SmallMachinePump.run_add, ih, ret]
  have le : n ≤ n*p := Nat.le_mul_of_pos_right _ hp
  refine ⟨_, confined y hy (n*p - n), ?_⟩
  rw [← SmallMachinePump.run_add, Nat.sub_add_cancel le, repeat_at]

end SmallMachine1494
