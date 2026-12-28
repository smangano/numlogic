import SmallMachine1494Merging

/-!
# From a fifteen-cell prefix estimate to the merging bound

The prefix estimate counts the ticks crossing all fifteen cells. Each
prefix has at most 291 possible endings, the possible state lists in
the remaining fourteen ticks. Multiplying by 291 and restoring the
fourteen powers gives the simpler all-width estimate 134 · 1.5159^n.

This file separates that counting argument from the finite verification
of the prefix estimate and the list of endings.
-/

namespace SmallMachine1494.Improved
open SmallMachineSlow SmallMachineGrowth

/-- Cover the state lists from the first m ticks and allow one of the
given endings. The prefix count is at most 155.65 · 1.5159^m. -/
def PrefixBound (endings : List (List State)) : Prop :=
  ∀ m : Nat, ∃ ws : List (List State),
    100 * ws.length * 10000^m ≤ 15565 * 15159^m ∧
    ∀ x : Nat, ∃ v ∈ ws, ∃ u ∈ endings, start 1494 x (m+14) = v ++ u

private theorem count_le {n : Nat} {ws : List (List State)}
    (covers : ∀ x < 2^n, start 1494 x n ∈ ws) : C n ≤ ws.length := by
  refine size_le (eraseDups_nodup _) ?_
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hw)
  exact covers x (List.mem_range.mp (List.mem_filter.mp hx).1)

private theorem append_length (ends ws : List (List State)) :
    (ws.flatMap fun v => ends.map (v ++ ·)).length = ends.length * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

variable (endings : List (List State)) (hlen : endings.length = 291)
    (hp : PrefixBound endings)
include hlen hp

theorem cover_exact (m : Nat) :
    ∃ ws : List (List State), 100 * ws.length * 10000^m ≤ 291 * 15565 * 15159^m ∧
      ∀ x : Nat, start 1494 x (m+14) ∈ ws := by
  obtain ⟨us, bound, cover⟩ := hp m
  refine ⟨us.flatMap (fun v => endings.map (v ++ ·)), ?_, ?_⟩
  · rw [append_length, hlen]
    calc
      _ = 291 * (100 * us.length * 10000^m) := by ac_rfl
      _ ≤ 291 * (15565 * 15159^m) := Nat.mul_le_mul_left _ bound
      _ = _ := (Nat.mul_assoc ..).symm
  · intro x
    obtain ⟨v,hv,u,hu,h⟩ := cover x
    rw [h]
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hu⟩

/-- Keep the exact factor 291 · 155.65 on the m = n − 14 prefix ticks. -/
theorem merging_exact (m : Nat) :
    100 * C (m+14) * 10000^m ≤ 291 * 15565 * 15159^m := by
  obtain ⟨ws, bound, cover⟩ := cover_exact endings hlen hp m
  have le : C (m+14) ≤ ws.length := count_le (fun x _ => cover x)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) bound

theorem column_cover (n : Nat) :
    ∃ ws : List (List State), ws.length * 10000^n ≤ 134 * 15159^n ∧
      ∀ x < 2^n, start 1494 x n ∈ ws := by
  by_cases small : n < 14
  · refine ⟨(List.range (2^n)).map (fun x => start 1494 x n), ?_, ?_⟩
    · rw [List.length_map, List.length_range]
      exact (by decide +kernel :
        ∀ k : Fin 14, 2^k.val * 10000^k.val ≤ 134 * 15159^k.val) ⟨n,small⟩
    · exact fun x hx => List.mem_map_of_mem (List.mem_range.mpr hx)
  obtain ⟨m,rfl⟩ : ∃ m, n = m+14 := ⟨n-14, by omega⟩
  obtain ⟨ws, bound, cover⟩ := cover_exact endings hlen hp m
  refine ⟨ws, ?_, fun x _ => cover x⟩
  have factor : 291 * 15565 * 10000^14 ≤ 100 * 134 * 15159^14 := by decide +kernel
  rw [Nat.pow_add, Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 by decide)
  calc
    _ = 100 * ws.length * 10000^m * 10000^14 := by ac_rfl
    _ ≤ 291 * 15565 * 15159^m * 10000^14 := Nat.mul_le_mul_right _ bound
    _ = 291 * 15565 * 10000^14 * 15159^m := by ac_rfl
    _ ≤ 100 * 134 * 15159^14 * 15159^m := Nat.mul_le_mul_right _ factor
    _ = _ := by ac_rfl

/-- C(n) ≤ 134 · 1.5159^n, for every input width. -/
theorem merging (n : Nat) : C n * 10000^n ≤ 134 * 15159^n := by
  obtain ⟨_, bound, cover⟩ := column_cover endings hlen hp n
  exact Nat.le_trans (Nat.mul_le_mul_right _ (count_le cover)) bound

/-- The column bound also counts distinct rows after n ticks, including
those starting with fewer than n bits. -/
theorem rows_bound (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (reachable : ∀ y ∈ xs, ∃ x < 2^n, run 1494 x n = y) :
    xs.length * 10000^n ≤ 134 * 15159^n := by
  obtain ⟨ws, bound, covers⟩ := column_cover endings hlen hp n
  have sub : xs ⊆ ws.map (fun w => stack 1494 w 0) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := reachable y hy
    refine List.mem_map.mpr ⟨_, covers x hx, ?_⟩
    simpa using (at_cut n x 0 hx).symm
  have le := size_le nd sub
  rw [List.length_map] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) bound

/-- The whole cycle must fit within n bits. Then going back n ticks
around the cycle supplies a permitted ancestor. -/
theorem periodic_rows_bound (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (periodic : ∀ y ∈ xs, ∃ p > 0, run 1494 y p = y)
    (confined : ∀ y ∈ xs, ∀ t, run 1494 y t < 2^n) :
    xs.length * 10000^n ≤ 134 * 15159^n := by
  apply rows_bound endings hlen hp n xs nd
  intro y hy
  obtain ⟨p, hp', ret⟩ := periodic y hy
  have repeat_at (k : Nat) : run 1494 y (k*p) = y := by
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih => rw [Nat.succ_mul, SmallMachinePump.run_add, ih, ret]
  have le : n ≤ n*p := Nat.le_mul_of_pos_right _ hp'
  refine ⟨_, confined y hy (n*p - n), ?_⟩
  rw [← SmallMachinePump.run_add, Nat.sub_add_cancel le, repeat_at]

omit hlen hp

/-- The new estimate beats the earlier 3.6 · 1.763^n from n = 24. -/
theorem beats_four_cells {n : Nat} (hn : 24 ≤ n) :
    5 * 134 * 15159^n < 18 * 17630^n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 24+k := ⟨n-24,by omega⟩
  have base : 5 * 134 * 15159^24 < 18 * 17630^24 := by decide +kernel
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc 18]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right base (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k))

/-- The new estimate beats counting n-bit inputs from n = 21. -/
theorem beats_inputs {n : Nat} (hn : 21 ≤ n) :
    134 * 15159^n < 2^(n-1) * 10000^n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 21+k := ⟨n-21,by omega⟩
  have base : 134 * 15159^21 < 2^20 * 10000^21 := by decide +kernel
  rw [show 21+k-1 = 20+k by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  calc
    _ = 134 * 15159^21 * 15159^k := (Nat.mul_assoc ..).symm
    _ < 2^20 * 10000^21 * 15159^k :=
      Nat.mul_lt_mul_of_pos_right base (Nat.pow_pos (by decide))
    _ ≤ 2^20 * 10000^21 * (2*10000)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

end SmallMachine1494.Improved
