import CollatzTwoUnit

/-!
# The common short-gap dynamics of the two surviving machines

At odd inputs pair x with 3x−2. At the intermediate even input of
a two-clock gap the pairing is 3x−4. The relation holds up to and
including the first odd input congruent to 5 modulo 8. That is exactly
where the next odd input requires at least three clocks. The theorems
below use the actual shortcut clocks, including intermediate even values.

This is a partial correspondence. It does not assert a conjugacy of
the complete dynamics or that the long-gap row must be visited.
-/

namespace CollatzShortConjugacy

open CollatzDescent CollatzDyadicGuard CollatzTwoUnit

def phi (x : Nat) := 3*x-2

def Related (x y : Nat) : Prop :=
  (x%2 = 1 ∧ y+2 = 3*x) ∨ (x%4 = 2 ∧ y+4 = 3*x)

theorem paired (x : Nat) (odd : x%2 = 1) : Related x (phi x) := by
  unfold phi Related
  omega

theorem row_equiv {x y : Nat} (h : Related x y) :
    (x%8 = 5 ↔ y%8 = 5) ∧ (x = 1 ↔ y = 1) ∧ x%2 = y%2 := by
  unfold Related at h
  omega

/-- Comparison against *any* odd reference level survives even at
the intermediate even clock, despite the changed translation. -/
theorem threshold_equiv {x y : Nat} (h : Related x y) (a : Nat) (odd : a%2 = 1) :
    a ≤ x ↔ phi a ≤ y := by
  unfold Related at h
  unfold phi
  omega

theorem advance {x y : Nat} (h : Related x y) (short : x%8 ≠ 5) :
    Related (step x) (neighbor y) := by
  unfold Related at *
  unfold neighbor step
  split <;> split <;> split <;> omega

/-- The first direct odd-to-odd step. -/
theorem gap_one (x : Nat) (row : x%4 = 3) :
    step x % 2 = 1 ∧ neighbor (phi x) = phi (step x) := by
  unfold phi neighbor step
  split <;> split <;> split <;> omega

/-- The two-clock odd-to-odd step, including the even intermediate value. -/
theorem gap_two (x : Nat) (row : x%8 = 1) :
    step x % 2 = 0 ∧ neighbor (phi x) % 2 = 0 ∧
    step (step x) % 2 = 1 ∧ neighbor (neighbor (phi x)) = phi (step (step x)) := by
  have h := advance (paired x (by omega)) (by omega)
  have ev : step x % 2 = 0 := by rw [step, if_neg (by omega)]; omega
  have h' := advance h (by omega)
  have odd : step (step x) % 2 = 1 := by
    rw [step, if_pos ev, step, if_neg (by omega)]
    omega
  refine ⟨ev, ((row_equiv h).2.2.symm.trans ev), odd, ?_⟩
  unfold Related at h'
  unfold phi at h' ⊢
  omega

/-- At the first long gap the first two outputs are even on both
sides. At the third clock one is odd and the other even, so one gap
is exactly three and the other is longer. -/
theorem long_gap (x : Nat) (row : x%8 = 5) :
    let y := phi x
    step x % 2 = 0 ∧ neighbor y % 2 = 0 ∧
    run step x 2 % 2 = 0 ∧ run neighbor y 2 % 2 = 0 ∧
    run neighbor y 3 + 1 = 3 * run step x 3 ∧
    run neighbor y 3 % 2 ≠ run step x 3 % 2 := by
  have one (n : Nat) (r : n%8 = 5) :
      step n % 2 = 0 ∧ run step n 2 % 2 = 0 ∧ 8 * run step n 3 = 3*n+1 := by
    have h : step n = (3*n+1)/2 := by rw [step, if_neg (by omega)]
    have k : step (step n) = step n / 2 := by rw [step, if_pos (by omega)]
    have l : step (step (step n)) = step (step n)/2 := by rw [step, if_pos (by omega)]
    simp only [run]
    omega
  let y := phi x
  have ry : y%8 = 5 := (row_equiv (paired x (by omega))).1.mp row
  have hx := one x row
  have hy := one y ry
  have i : neighbor y = step y := by rw [neighbor, if_neg (by omega)]
  have j : neighbor (step y) = step (step y) := by rw [neighbor, if_neg (by omega)]
  have k : neighbor (step (step y)) = step (step (step y)) := by
    have : step (step y) % 2 = 0 := hy.2.1
    rw [neighbor, if_neg (by omega)]
  change step x % 2 = 0 ∧ neighbor y % 2 = 0 ∧
    run step x 2 % 2 = 0 ∧ run neighbor y 2 % 2 = 0 ∧
    run neighbor y 3 + 1 = 3 * run step x 3 ∧
    run neighbor y 3 % 2 ≠ run step x 3 % 2
  simp only [run, i, j, k] at hx hy ⊢
  have rel : y+2 = 3*x := by unfold y phi; omega
  omega

/-- The long gap need not destroy the pairing permanently. On this
whole cylinder T has gaps [4,1] and G has gaps [3,2]. The starts and
the endpoints are paired, and the two blocks consume the same five
clocks. All three proper internal even values on T are displayed. -/
theorem long_return (u : Nat) :
    let x := 64*u+37
    let y := phi x
    run step x 1 = 96*u+56 ∧ run step x 2 = 48*u+28 ∧
    run step x 3 = 24*u+14 ∧ run step x 4 = 12*u+7 ∧
    run step x 5 = 18*u+11 ∧
    run neighbor y 1 = 288*u+164 ∧ run neighbor y 2 = 144*u+82 ∧
    run neighbor y 3 = 72*u+41 ∧ run neighbor y 4 = 108*u+62 ∧
    run neighbor y 5 = 54*u+31 ∧ run neighbor y 5 = phi (run step x 5) := by
  have a : step (64*u+37) = 96*u+56 := by rw [step, if_neg (by omega)]; omega
  have b : step (96*u+56) = 48*u+28 := by rw [step, if_pos (by omega)]; omega
  have c : step (48*u+28) = 24*u+14 := by rw [step, if_pos (by omega)]; omega
  have d : step (24*u+14) = 12*u+7 := by rw [step, if_pos (by omega)]; omega
  have e : step (12*u+7) = 18*u+11 := by rw [step, if_neg (by omega)]; omega
  have aa : neighbor (phi (64*u+37)) = 288*u+164 := by
    unfold phi
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega
  have bb : neighbor (288*u+164) = 144*u+82 := by
    rw [neighbor, if_neg (by omega), step, if_pos (by omega)]
    omega
  have cc : neighbor (144*u+82) = 72*u+41 := by
    rw [neighbor, if_neg (by omega), step, if_pos (by omega)]
    omega
  have dd : neighbor (72*u+41) = 108*u+62 := by
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega
  have ee : neighbor (108*u+62) = 54*u+31 := by
    rw [neighbor, if_neg (by omega), step, if_pos (by omega)]
    omega
  simp only [run, a, b, c, d, e, aa, bb, cc, dd, ee, true_and]
  unfold phi
  omega

/-- Avoid the long-gap row at input times 0 through t−1. -/
def Short (f : Nat → Nat) (x t : Nat) : Prop :=
  ∀ i < t, run f x i % 8 ≠ 5

theorem short_succ (f : Nat → Nat) (x t : Nat) :
    Short f x (t+1) ↔ x%8 ≠ 5 ∧ Short f (f x) t := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun i lt => h (i+1) (by omega)⟩
  · rintro ⟨head, tail⟩ (_|i) lt
    · exact head
    · exact tail i (by omega)

theorem short_equiv {x y : Nat} (h : Related x y) (t : Nat) :
    Short step x t ↔ Short neighbor y t := by
  induction t generalizing x y with
  | zero => simp [Short]
  | succ t ih =>
    have neq : x%8 ≠ 5 ↔ y%8 ≠ 5 := not_congr (row_equiv h).1
    rw [short_succ, short_succ, ← neq]
    exact and_congr_right fun ok => ih (advance h ok)

theorem related_run {x y t : Nat} (h : Related x y) (s : Short step x t) :
    Related (run step x t) (run neighbor y t) := by
  induction t generalizing x y with
  | zero => exact h
  | succ t ih =>
    obtain ⟨ok, tail⟩ := (short_succ _ _ _).mp s
    exact ih (advance h ok) tail

def NoDrop (f : Nat → Nat) (x t : Nat) : Prop :=
  ∀ i ≤ t, x ≤ run f x i

theorem prepend {f : Nat → Nat} {u y t : Nat} (eq : f u = y) (lt : u < y)
    (s : NoDrop f y t) : NoDrop f u (t+1) := by
  rintro (_|i) le
  · exact Nat.le_refl _
  · rw [run, eq]
    exact Nat.le_trans (Nat.le_of_lt lt) (s i (by omega))

/-- Every nontrivial paired G seed has a smaller direct predecessor.
The corresponding smaller input is itself 3 modulo 4. -/
theorem paired_predecessor (x : Nat) (odd : x%2 = 1) (big : 1 < x) :
    1 < 2*x-3 ∧ 2*x-3 < phi x ∧ (2*x-3)%4 = 3 ∧ neighbor (2*x-3) = phi x := by
  unfold phi
  rw [neighbor, if_pos (by omega), step, if_neg (by omega)]
  omega

/-- The two least-seed problems rule out different ternary residues.
These exclusions apply even when long gaps occur later. -/
theorem ternary_predecessors (y : Nat) (odd : y%2 = 1) (big : 1 < y) :
    (y%3 = 2 → ∃ u, 1 < u ∧ u < y ∧ step u = y) ∧
    (y%3 = 1 → ∃ u, 1 < u ∧ u < y ∧ neighbor u = y) := by
  constructor
  · intro row
    exact ⟨(2*y-1)/3, by omega, by omega, by rw [step, if_neg (by omega)]; omega⟩
  · intro row
    exact ⟨(2*y-5)/3, by omega, by omega, by
      rw [neighbor, if_pos (by omega), step, if_neg (by omega)]
      omega⟩

/-- The same first descent time if descent precedes or coincides
with entry into the long-gap row. -/
theorem noDrop_equiv (x t : Nat) (odd : x%2 = 1) (s : Short step x t) :
    NoDrop step x t ↔ NoDrop neighbor (phi x) t := by
  have comp (i : Nat) (le : i ≤ t) : x ≤ run step x i ↔ phi x ≤ run neighbor (phi x) i :=
    threshold_equiv (related_run (paired x odd) (fun j lt => s j (by omega))) x odd
  exact ⟨fun h i le => (comp i le).mp (h i le), fun h i le => (comp i le).mpr (h i le)⟩

def Survivor (f : Nat → Nat) (x t : Nat) : Prop :=
  x%2 = 1 ∧ 1 < x ∧ Short f x t ∧ NoDrop f x t

/-- Every short Collatz survivor corresponds to a short neighbor
survivor in ternary residue 1 and vice versa. -/
theorem survivor_iff (x t : Nat) (odd : x%2 = 1) :
    Survivor step x t ↔ Survivor neighbor (phi x) t := by
  have row := row_equiv (paired x odd)
  have big : 1 < x ↔ 1 < phi x := by unfold phi; omega
  unfold Survivor
  rw [← row.2.2, ← big, ← short_equiv (paired x odd)]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun s => noDrop_equiv x t odd s

/-- The paired seed is never the least G seed. Prepending its smaller
predecessor improves the factor 3 in the forward bound to 2, gaining
one clock in the process. -/
theorem precursor_survives {x t : Nat} (s : Survivor step x t) :
    Survivor neighbor (2*x-3) (t+1) := by
  obtain ⟨big, lt, row, eq⟩ := paired_predecessor x s.1 s.2.1
  obtain ⟨_, _, sh, nd⟩ := (survivor_iff x t s.1).mp s
  refine ⟨by omega, big, (short_succ _ _ _).mpr ⟨by omega, ?_⟩, prepend eq lt nd⟩
  rw [eq]
  exact sh

/-- Exact transfer of a cutoff on the least seed, restricted to
the short trajectories and the indicated ternary residue on G. -/
theorem cutoff_iff (B t : Nat) :
    (∃ x ≤ B, Survivor step x t) ↔
    (∃ y ≤ phi B, y%3 = 1 ∧ Survivor neighbor y t) := by
  constructor
  · rintro ⟨x, le, ok⟩
    have := ok.2.1
    exact ⟨phi x, by unfold phi; omega, by unfold phi; omega, (survivor_iff x t ok.1).mp ok⟩
  · rintro ⟨y, le, row, ok⟩
    have odd := ok.1
    have big := ok.2.1
    let x := (y+2)/3
    have eq : y = phi x := by unfold x phi; omega
    have ox : x%2 = 1 := by unfold x; omega
    refine ⟨x, by unfold x; unfold phi at le; omega, (survivor_iff x t ox).mpr ?_⟩
    rw [← eq]
    exact ok

/-- All inputs in a window avoid both 1 and the long-gap row. -/
def Clean (f : Nat → Nat) (x t : Nat) : Prop :=
  ∀ i < t, 1 < run f x i ∧ run f x i % 8 ≠ 5

theorem clean_equiv {x y : Nat} (h : Related x y) (t : Nat) :
    Clean step x t ↔ Clean neighbor y t := by
  have comp (s : Short step x t) (i : Nat) (hi : i < t) :
      (1 < run step x i ∧ run step x i % 8 ≠ 5) ↔
      (1 < run neighbor y i ∧ run neighbor y i % 8 ≠ 5) := by
    have r := related_run (t := i) h (fun j hj => s j (by omega))
    have eq := row_equiv r
    unfold Related at r
    omega
  constructor
  · exact fun c i hi => (comp (fun j hj => (c j hj).2) i hi).mp (c i hi)
  · intro c i hi
    have s := (short_equiv h t).mpr (fun j hj => (c j hj).2)
    exact (comp s i hi).mpr (c i hi)

private theorem run_add (f : Nat → Nat) (n j t : Nat) :
    run f n (j+t) = run f (run f n j) t := by
  induction j generalizing n with
  | zero => simp [run]
  | succ j ih => rw [Nat.succ_add, run, ih]; rfl

/-! ## A family of exact returns through long gaps -/

/-- x and z are successive odd inputs with exactly a shortcut clocks
between them. -/
def Gap (f : Nat → Nat) (x a z : Nat) : Prop :=
  x%2 = 1 ∧ z%2 = 1 ∧ run f x a = z ∧ 0 < a ∧
  ∀ i, 0 < i → i < a → run f x i % 2 = 0

private theorem halves (f : Nat → Nat) (even : ∀ n, f (2*n) = n) (n z : Nat) :
    run f (2^n*z) n = z ∧ ∀ i < n, run f (2^n*z) i % 2 = 0 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    constructor
    · rw [run, even, ih.1]
    · rintro (_|i) lt
      · simp [run]
      · rw [run, even]
        exact ih.2 i (by omega)

private theorem gap_of_first {f : Nat → Nat} (even : ∀ n, f (2*n) = n)
    {x n z : Nat} (hx : x%2 = 1) (hz : z%2 = 1) (eq : f x = 2^n*z) :
    Gap f x (n+1) z := by
  obtain ⟨endpt, mid⟩ := halves f even n z
  refine ⟨hx, hz, by rw [run, eq, endpt], by omega, ?_⟩
  rintro (_|i) pos lt
  · omega
  · rw [run, eq]
    exact mid i (by omega)

/-- The affine relation between odd inputs inside the longer block.
The two clocks differ by one until the final gap. -/
def psi (x : Nat) := 6*x-1

theorem link_entry (x z : Nat) (eq : 3*x+1 = 16*z) (odd : z%2 = 1) :
    Gap step x 4 z ∧ Gap neighbor (phi x) 3 (psi z) := by
  unfold phi psi
  constructor
  · apply gap_of_first (n := 3) (by simp [step]) (by omega) odd
    rw [step, if_neg (by omega)]
    omega
  · apply gap_of_first (n := 2) neighbor_spec.2.1 (by omega) (by omega)
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega

theorem link_loop (x z : Nat) (eq : 3*x+1 = 8*z) (odd : z%2 = 1) :
    Gap step x 3 z ∧ Gap neighbor (psi x) 3 (psi z) := by
  unfold psi
  constructor
  · apply gap_of_first (n := 2) (by simp [step]) (by omega) odd
    rw [step, if_neg (by omega)]
    omega
  · apply gap_of_first (n := 2) neighbor_spec.2.1 (by omega) (by omega)
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega

theorem link_exit (x z : Nat) (eq : 3*x+1 = 2*z) (odd : z%2 = 1) :
    Gap step x 1 z ∧ Gap neighbor (psi x) 2 (phi z) := by
  unfold phi psi
  constructor
  · apply gap_of_first (n := 0) (by simp [step]) (by omega) odd
    rw [step, if_neg (by omega)]
    omega
  · apply gap_of_first (n := 1) neighbor_spec.2.1 (by omega) (by omega)
    rw [neighbor, if_neg (by omega), step, if_neg (by omega)]
    omega

/-- An arithmetic certificate for k consecutive T gaps of length 3. -/
def Threes : Nat → Nat → Nat → Prop
  | 0, x, z => x = z
  | k+1, x, z => ∃ u, 3*x+1 = 8*u ∧ u%2 = 1 ∧ Threes k u z

theorem link_loops {k x z : Nat} (path : Threes k x z) :
    run step x (3*k) = z ∧ run neighbor (psi x) (3*k) = psi z := by
  induction k generalizing x with
  | zero =>
    change x = z at path
    simp [path, run]
  | succ k ih =>
    obtain ⟨u, eq, odd, tail⟩ := path
    obtain ⟨a,b⟩ := link_loop x u eq odd
    rw [Nat.mul_succ, Nat.add_comm (3*k), run_add, run_add, a.2.2.1, b.2.2.1]
    exact ih tail

/-- A whole block [4, 3 repeated k times, 1] on T corresponds to
[3, 3 repeated k times, 2] on G. The local lemmas verify the gaps
and this theorem restores the paired states at the same clock. -/
theorem long_return_family {k x u v z : Nat}
    (first : 3*x+1 = 16*u) (ou : u%2 = 1) (path : Threes k u v)
    (last : 3*v+1 = 2*z) (oz : z%2 = 1) :
    run step x (3*k+5) = z ∧ run neighbor (phi x) (3*k+5) = phi z := by
  obtain ⟨a, b⟩ := link_entry x u first ou
  obtain ⟨c, d⟩ := link_loops path
  obtain ⟨e, g⟩ := link_exit v z last oz
  constructor
  · rw [show 3*k+5 = 4+(3*k+1) by omega, run_add, a.2.2.1, run_add, c, e.2.2.1]
  · rw [show 3*k+5 = 3+(3*k+2) by omega, run_add, b.2.2.1, run_add, d, g.2.2.1]

/-! ## Finite and infinite bounds for the short-gap subsystem -/

/-- A bound for short no-drop tests gives a bound for arbitrary clean
windows. Each new record low costs at most t+1 clocks, and there are
at most B such records. The orbit may be larger than B between them. -/
theorem no_clean_of_cutoff (f : Nat → Nat) (even : ∀ n, n%2 = 0 → f n = n/2)
    (B t : Nat) (cut : ∀ n ≤ B, ¬ Survivor f n t) :
    ∀ x ≤ B, ¬ Clean f x (B*(t+1)+1) := by
  induction B with
  | zero =>
    intro x le c
    have h : 1 < x := (c 0 (by omega)).1
    omega
  | succ B ih =>
    intro x le c
    rw [Nat.succ_mul] at c
    have big : 1 < x := (c 0 (by omega)).1
    have descent : ∃ i ≤ t+1, run f x i < x := by
      by_cases ev : x%2 = 0
      · exact ⟨1, by omega, by change f x < x; rw [even x ev]; omega⟩
      apply Classical.byContradiction
      intro no
      apply cut x le
      refine ⟨by omega, big, fun i hi => (c i (by omega)).2, fun i hi => ?_⟩
      exact Nat.le_of_not_gt (fun lt => no ⟨i, by omega, lt⟩)
    obtain ⟨i, hi, drop⟩ := descent
    apply ih (fun n hn => cut n (by omega)) (run f x i) (by omega)
    intro j hj
    rw [← run_add]
    exact c (i+j) (by omega)

/-- For every G survivor of at least two clocks, the first input
must be 3 mod 4. Its image is paired with the T seed (y+3)/2 ≤ y.
This transfer includes starts outside ternary residue 1. -/
theorem enter_pair (y t : Nat) (s : Survivor neighbor y (t+2)) :
    y%4 = 3 ∧ (y+3)/2 % 2 = 1 ∧ neighbor y = phi ((y+3)/2) ∧
    Clean step ((y+3)/2) (t+1) := by
  obtain ⟨odd, big, sh, nd⟩ := s
  have r : y%4 = 3 := by
    apply Classical.byContradiction
    intro other
    have stop : y ≤ neighbor (neighbor y) := nd 2 (by omega)
    have first : neighbor y = (3*y+1)/2 := by
      rw [neighbor, if_neg other, step, if_neg (by omega)]
    rw [first, neighbor, if_neg (by omega), step, if_pos (by omega)] at stop
    omega
  have odd' : (y+3)/2 % 2 = 1 := by omega
  have eq : neighbor y = phi ((y+3)/2) := by
    rw [neighbor, if_pos r, step, if_neg (by omega)]
    unfold phi
    omega
  refine ⟨r, odd', eq, (clean_equiv (paired _ odd') _).mpr ?_⟩
  rw [← eq]
  intro i hi
  exact ⟨Nat.lt_of_lt_of_le big (nd (i+1) (by omega)), sh (i+1) (by omega)⟩

/-- Backing up one step on G changes the comparison level on T to
(2x−1)/3. The apparent one-unit rounding issue at an even T value
is harmless, because the preceding odd value is strictly smaller. -/
theorem precursor_iff (x t : Nat) (odd : x%2 = 1) (big : 1 < x) :
    Survivor neighbor (2*x-3) (t+1) ↔
    Short step x t ∧ ∀ i ≤ t, 2*x ≤ 3*run step x i + 1 := by
  obtain ⟨large, _, row, eq⟩ := paired_predecessor x odd big
  have rel (s : Short step x t) (i : Nat) (le : i ≤ t) :
      Related (run step x i) (run neighbor (phi x) i) :=
    related_run (paired x odd) (fun j hj => s j (by omega))
  constructor
  · rintro ⟨_, _, sh, nd⟩
    have tail := ((short_succ _ _ _).mp sh).2
    rw [eq] at tail
    have s := (short_equiv (paired x odd) t).mpr tail
    refine ⟨s, fun i le => ?_⟩
    have bound := nd (i+1) (by omega)
    rw [run, eq] at bound
    have link := rel s i le
    unfold Related at link
    omega
  · rintro ⟨s, floor⟩
    refine ⟨by omega, large, (short_succ _ _ _).mpr ⟨by omega, ?_⟩, ?_⟩
    · rw [eq]
      exact (short_equiv (paired x odd) t).mp s
    rintro (_|i) le
    · exact Nat.le_refl _
    rw [run, eq]
    have link := rel s i (by omega)
    have current := floor i (by omega)
    unfold Related at link
    cases i with
    | zero =>
      change 2*x-3 ≤ phi x
      unfold phi
      omega
    | succ i =>
      have prev := rel s i (by omega)
      have prevFloor := floor i (by omega)
      unfold Related at prev
      rw [run_add step x i 1] at link current
      have last : run step (run step x i) 1 = step (run step x i) := rfl
      rw [last, step] at link current
      split at link <;> split at current <;> omega

/-- The unrestricted ternary residue on the G side corresponds
exactly to a relaxed height threshold on the T side. -/
theorem relaxed_cutoff_iff (B t : Nat) :
    (∃ y ≤ 2*B-3, Survivor neighbor y (t+2)) ↔
    (∃ x ≤ B, x%2 = 1 ∧ 1 < x ∧ Short step x (t+1) ∧
      ∀ i ≤ t+1, 2*x ≤ 3*run step x i + 1) := by
  constructor
  · rintro ⟨y, le, s⟩
    obtain ⟨row, odd, _, _⟩ := enter_pair y t s
    have big := s.2.1
    refine ⟨(y+3)/2, by omega, odd, by omega, (precursor_iff _ _ odd (by omega)).mp ?_⟩
    rw [show 2*((y+3)/2)-3 = y by omega]
    exact s
  · rintro ⟨x, le, odd, big, sh, floor⟩
    exact ⟨2*x-3, by omega, (precursor_iff x _ odd big).mpr ⟨sh, floor⟩⟩

/-- A finite lower bound on the restricted T minimum transfers to a
finite bound for all G residues with an explicit time cost. -/
theorem transfer_cutoff (B t : Nat) (cut : ∀ x ≤ B, ¬ Survivor step x t) :
    ∀ y ≤ 2*B-3, ¬ Survivor neighbor y (B*(t+1)+2) := by
  intro y le s
  have big := s.2.1
  have clean := (enter_pair y _ s).2.2.2
  exact no_clean_of_cutoff step (fun n ev => by rw [step, if_pos ev]) B t cut
    ((y+3)/2) (by omega) clean

/-- Every fixed cutoff is eventually free of short no-drop starts.
This definition makes sense even when a finite survivor set is empty. -/
def ShortBounds (f : Nat → Nat) : Prop :=
  ∀ B, ∃ t, ∀ x ≤ B, ¬ Survivor f x t

theorem short_bounds_iff : ShortBounds step ↔ ShortBounds neighbor := by
  constructor
  · intro bounds B
    obtain ⟨t, cut⟩ := bounds (B+3)
    exact ⟨(B+3)*(t+1)+2, fun y le => transfer_cutoff (B+3) t cut y (by omega)⟩
  · intro bounds B
    obtain ⟨t, cut⟩ := bounds (phi B)
    refine ⟨t, fun x le s => ?_⟩
    obtain ⟨y, ly, _, sy⟩ := (cutoff_iff B t).mp ⟨x, le, s⟩
    exact cut y ly sy

/-- An orbit avoiding both 1 and the long-gap row at every clock.
This includes cycles and nonrepeating orbits. -/
def Avoidance (f : Nat → Nat) : Prop :=
  ∃ x, ∀ i, 1 < run f x i ∧ run f x i % 8 ≠ 5

theorem bounds_iff_no_avoidance (f : Nat → Nat)
    (even : ∀ n, n%2 = 0 → f n = n/2) :
    ShortBounds f ↔ ¬ Avoidance f := by
  constructor
  · rintro bounds ⟨x, avoids⟩
    obtain ⟨t, cut⟩ := bounds x
    exact no_clean_of_cutoff f even x t cut x (Nat.le_refl x) (fun i _ => avoids i)
  · intro none B
    induction B with
    | zero =>
      exact ⟨0, fun x le s => by have := s.2.1; omega⟩
    | succ B ih =>
      obtain ⟨t, cut⟩ := ih
      have hit : ∃ i, ¬ (1 < run f (B+1) i ∧ run f (B+1) i % 8 ≠ 5) := by
        apply Classical.byContradiction
        intro miss
        exact none ⟨B+1, fun i => Classical.byContradiction (fun h => miss ⟨i,h⟩)⟩
      obtain ⟨i, bad⟩ := hit
      refine ⟨t+i+1, fun x le s => ?_⟩
      obtain ⟨odd, big, sh, nd⟩ := s
      by_cases small : x ≤ B
      · exact cut _ small ⟨odd, big, fun j hj => sh j (by omega), fun j hj => nd j (by omega)⟩
      · have eq : x = B+1 := by omega
        subst x
        exact bad ⟨Nat.lt_of_lt_of_le big (nd i (by omega)), sh i (by omega)⟩

/-- The two machines share exactly the same existential obstruction
on the short-gap subsystem, with no ternary restriction on the seed. -/
theorem avoidance_iff : Avoidance step ↔ Avoidance neighbor := by
  have t := bounds_iff_no_avoidance step (fun n ev => by rw [step, if_pos ev])
  have g := bounds_iff_no_avoidance neighbor (fun n ev => by
    rw [neighbor, if_neg (by omega), step, if_pos ev])
  have h := short_bounds_iff
  rw [t, g] at h
  exact ⟨fun a => Classical.byContradiction (fun n => h.mpr n a),
    fun a => Classical.byContradiction (fun n => h.mp n a)⟩

end CollatzShortConjugacy
