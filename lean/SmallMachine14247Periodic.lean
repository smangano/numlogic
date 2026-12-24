import SmallMachine14247Growth

/-!
# The periodic words of the deletion-free scanner G

A low-end zero is already stable. An odd word admits a five-bit cut
after four steps, with at most one more step for the cut to be a tile.
The cut leaves a suffix that can be treated independently. Thus each
four steps account for at least five cells, until the whole word is tiled.
-/

namespace SmallMachine14247

/-- Concatenations of single zeros and the four five-bit tiles, low bit first.
High-end padding by zeros has no effect on the represented natural number. -/
inductive Tiled : Nat → Prop where
  | zero : Tiled 0
  | even {x : Nat} : Tiled x → Tiled (2*x)
  | tile {r y : Nat} : Tile r → Tiled y → Tiled (r + 32*y)

theorem iterG_zero (t : Nat) : iterG 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterG, ih, G_zero]

theorem iterG_even (x t : Nat) : iterG (2*x) t = 2 * iterG x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterG, ih, G_even, iterG]

theorem G_pos (x : Nat) (hx : 0 < x) : 0 < G x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2 = 0
    · have h' := ih (x/2) (by omega) (by omega)
      rw [show x = 2*(x/2) by omega, G_even]
      omega
    by_cases h' : x%4 = 1
    · rw [show x = 4*(x/4)+1 by omega, G_10b]
      omega
    rw [show x = 4*(x/4)+3 by omega, G_11]
    omega

theorem iterG_pos (x t : Nat) (hx : 0 < x) : 0 < iterG x t := by
  induction t with
  | zero => exact hx
  | succ t ih => exact G_pos _ ih

theorem Tiled.step {x : Nat} (hx : Tiled x) : Tiled (G x) := by
  induction hx with
  | zero => rw [G_zero]; exact .zero
  | even _ ih => rw [G_even]; exact .even ih
  | tile hr _ ih => rw [tile_step _ _ hr]; exact .tile (tile_next _ hr) ih

theorem Tiled.iter {x : Nat} (hx : Tiled x) (t : Nat) : Tiled (iterG x t) := by
  induction t with
  | zero => exact hx
  | succ t ih => exact ih.step

theorem Tiled.four {x : Nat} (hx : Tiled x) : iterG x 4 = x := by
  induction hx with
  | zero => exact iterG_zero _
  | even _ ih => rw [iterG_even, ih]
  | tile hr _ ih => rw [tile_period _ _ hr, ih]

/-- Every nonzero tiled word has *least* period four. Its lowest tile
already distinguishes all four phases. -/
theorem Tiled.no_short {x : Nat} (hx : Tiled x) (pos : 0 < x)
    (p : Nat) (hp : 0 < p) (lt : p < 4) : iterG x p ≠ x := by
  induction hx with
  | zero => omega
  | even _ ih =>
    rw [iterG_even]
    have h := ih (by omega)
    omega
  | @tile r y hr _ _ =>
    intro eq
    have small : r < 32 := by unfold Tile at hr; omega
    have phase := iterG_mod (r + 32*y) r p (by omega)
    rw [eq, show (r + 32*y)%32 = r by omega] at phase
    have three : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    have ne : r ≠ iterG r p % 32 := by
      rcases hr with h|h|h|h <;> rcases three with l|l|l <;> rw [h,l] <;> decide +kernel
    exact ne phase

/-- The one extra residue 23 already passes all higher bits to G. -/
private theorem cut (r y t : Nat) (hr : Tile r ∨ r = 23) :
    iterG (r + 32*y) t = iterG r t + 32 * iterG y t ∧
    (0 < t → Tile (iterG r t)) := by
  induction t with
  | zero => exact ⟨rfl, by omega⟩
  | succ t ih =>
    rw [iterG, ih.1, iterG, iterG]
    have h : Tile (iterG r t) ∨ iterG r t = 23 := by
      cases t with
      | zero => exact hr
      | succ t => exact .inl (ih.2 (by omega))
    rcases h with h|h
    · exact ⟨tile_step _ _ h, fun _ => tile_next _ h⟩
    · rw [h, extra, show G 23 = 29 by decide +kernel]
      exact ⟨rfl, fun _ => by unfold Tile; decide⟩

/-- At time 4k, if the word fits inside 5k bits, one more tick suffices.
In the odd case, start the suffix clock after four ticks, without waiting
for the first five bits to become a tile. -/
theorem close (x k : Nat) (h : iterG x (4*k) < 2^(5*k)) :
    Tiled (iterG x (4*k+1)) := by
  induction k generalizing x with
  | zero =>
    change x < 1 at h
    rw [show x = 0 by omega, iterG_zero]
    exact .zero
  | succ k ih =>
    induction x using Nat.strongRecOn with
    | ind x smaller =>
      by_cases hx : x = 0
      · rw [hx, iterG_zero]; exact .zero
      by_cases even : x%2 = 0
      · have e : x = 2*(x/2) := by omega
        rw [e, iterG_even] at h ⊢
        exact .even (smaller (x/2) (by omega) (by omega))
      have hr := ready x (by omega)
      let r := iterG x 4 % 32
      let y := iterG x 4 / 32
      have split : iterG x 4 = r + 32*y := (Nat.mod_add_div _ _).symm
      rw [show 4*(k+1) = 4+4*k by omega, iterG_add, split, (cut r y (4*k) hr).1,
          show 5*(k+1) = 5+5*k by omega, Nat.pow_add, show 2^5 = 32 by decide] at h
      have tail := ih y (by omega)
      have endCut := cut r y (4*k+1) hr
      rw [show 4*(k+1)+1 = 4+(4*k+1) by omega, iterG_add, split, endCut.1]
      exact .tile (endCut.2 (by omega)) tail

private theorem repeats (x p t : Nat) (h : iterG x p = x) : iterG x (p*t) = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, iterG_add, ih, h]

/-- The cycle classification alone needs no height estimate. A returning
word fits in its original width at arbitrarily late multiples of four. -/
theorem periodic_iff_tiled (x : Nat) :
    (∃ p, 0 < p ∧ iterG x p = x) ↔ Tiled x := by
  constructor
  · rintro ⟨p,hp,ret⟩
    have recurs : iterG x (4*(p*x)) = x := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 p, Nat.mul_assoc]
      exact repeats x p _ ret
    have small : iterG x (4*(p*x)) < 2^(5*(p*x)) := by
      rw [recurs]
      have h := Nat.le_mul_of_pos_left x hp
      exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have h := close x _ small
    rw [iterG, recurs] at h
    have back := h.iter (p-1)
    change Tiled (iterG (iterG x 1) (p-1)) at back
    rwa [← iterG_add, show 1+(p-1) = p by omega, ret] at back
  · exact fun h => ⟨4, by decide, h.four⟩

theorem ten_iter (x n k : Nat) (hx : x < 2^n) :
    iterG x (10*k) < 2^(n+12*k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [show 10*(k+1) = 10*k+10 by omega, iterG_add,
        show n+12*(k+1) = n+12*k+12 by omega]
    exact ten_bound _ _ ih

/-- After 20n steps an n-bit seed fits in 25n bits, just within the
reach of 5n cuts. -/
theorem eventually_tiled (x n : Nat) (hx : x < 2^n) : Tiled (iterG x (20*n+1)) := by
  have height := ten_iter x n (2*n) hx
  rw [show 10*(2*n) = 4*(5*n) by omega, show n+12*(2*n) = 5*(5*n) by omega] at height
  rw [show 20*n = 4*(5*n) by omega]
  exact close x _ height

theorem tiled_after (x n t : Nat) (hx : x < 2^n) (ht : 20*n+1 ≤ t) :
    Tiled (iterG x t) := by
  have h := (eventually_tiled x n hx).iter (t-(20*n+1))
  rwa [← iterG_add, Nat.add_sub_of_le ht] at h

theorem period_four_after (x n t : Nat) (hx : x < 2^n) (ht : 20*n+1 ≤ t) :
    iterG x (t+4) = iterG x t := by
  rw [iterG_add, (tiled_after x n t hx ht).four]

theorem no_short_after (x n t p : Nat) (pos : 0 < x) (hx : x < 2^n)
    (ht : 20*n+1 ≤ t) (hp : 0 < p) (lt : p < 4) : iterG x (t+p) ≠ iterG x t := by
  rw [iterG_add]
  exact (tiled_after x n t hx ht).no_short (iterG_pos x t pos) p hp lt

theorem eventually_periodic (x : Nat) :
    ∃ t₀, ∀ t ≥ t₀, iterG x (t+4) = iterG x t :=
  ⟨20*(x.log2+1)+1, fun t ht => period_four_after x _ t Nat.lt_log2_self ht⟩

/-- The sharper guess that width alone bounds the transient fails at 9.
    A four-step return fails at tick 4 and holds at tick 5. -/
theorem transient_example :
    iterG 9 8 ≠ iterG 9 4 ∧ iterG 9 9 = iterG 9 5 := by decide +kernel

/-- Deletion in the original tick can destroy this invariant. -/
theorem deletion_example :
    Tiled 14 ∧ ¬ Tiled (SmallMachineSlow.tick 14247 14) := by
  constructor
  · exact .even (.tile (r := 7) (y := 0) (by unfold Tile; decide) .zero)
  · intro h
    have ne : iterG (SmallMachineSlow.tick 14247 14) 4 ≠
        SmallMachineSlow.tick 14247 14 := by decide +kernel
    exact ne h.four

end SmallMachine14247
