import CollatzSparseMachine
import CollatzUnitGuard
import CollatzRosser
import CollatzRegisterTable
import CollatzDyadicGuard

/-!
# Three forms of closeness to the shortcut map

An explicit time bound and a zero-density set of edits hold for the
unit guard. A separate construction embeds a register program in a
fixed finite residue table of arbitrarily small exceptional fraction.
All proof-theoretic interfaces below distinguish standard truth from
proof in an object system. See CollatzRosser for their precise premises.
-/

namespace CollatzIndependence

open CollatzDescent CollatzWidthGrowth CollatzSparseMachine CollatzRosser

def budget (n : Nat) := 2 * (n.log2 + 1)

theorem monotone (a b : Nat) (le : a ≤ b) : budget a ≤ budget b := by
  unfold budget
  by_cases z : a = 0
  · simp [z]; omega
  have := (Nat.le_log2 (by omega : b ≠ 0)).mpr
    (Nat.le_trans (Nat.log2_self_le z) le)
  omega

def edits (bad : Nat → Bool) (N : Nat) : Nat :=
  ((List.range N).filter (fun n => decide (CollatzUnitGuard.guarded bad budget n ≠ step n))).length

/-- No global assumption is needed to count edits up to a given width.
Only codes through 5m are inspected on inputs below 2^(5m). -/
theorem edits_bound (bad : Nat → Bool) (m : Nat)
    (clear : ∀ p ≤ 5*m, bad p = false) :
    edits bad (32^m) ≤ 27^m + 29^m := by
  rw [show 32^m = size m by unfold size; rw [Nat.pow_mul]]
  apply count_bound
  intro a small large desc
  have pos : a ≠ 0 := by
    have : 0 < 27^m := Nat.pow_pos (by decide)
    omega
  have bits := (Nat.log2_lt pos).mpr small
  have off : CollatzUnitGuard.flagged bad a = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨p, le, yes⟩ := (CollatzUnitGuard.flagged_iff bad a).mp hit
    have := clear p (by omega)
    simp [yes] at this
  have width : 4*m ≤ a.log2 := by
    apply (Nat.le_log2 pos).mpr
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by decide) _) large
  have same := CollatzUnitGuard.guarded_agrees_of_unflagged bad budget a off
    ⟨5*m, by unfold budget; omega, desc⟩
  simp [same]

private theorem edits_mono (bad : Nat → Bool) (x y : Nat) (le : x ≤ y) :
    edits bad x ≤ edits bad y :=
  ((List.range_sublist.mpr le).filter _).length_le

/-- Natural density zero over arbitrary initial intervals. K can be
chosen arbitrarily large. The threshold may depend on K. -/
theorem density_zero (bad : Nat → Bool) (clear : ∀ p, bad p = false) (K : Nat) :
    ∃ N, ∀ n ≥ N, K * edits bad n < n := by
  obtain ⟨r, overtakes⟩ := larger_power_overtakes 29 32 (58*K) (by decide) (by decide)
  refine ⟨32^r, fun n big => ?_⟩
  have nz : n ≠ 0 := by have : 0 < 32^r := Nat.pow_pos (by decide); omega
  let m := n.log2 / 5
  have low : 32^m ≤ n := by
    rw [show 32 = 2^5 by decide, ← Nat.pow_mul]
    exact (Nat.le_log2 nz).mp (by dsimp [m]; omega)
  have high : n < 32^(m+1) := by
    rw [show 32 = 2^5 by decide, ← Nat.pow_mul]
    exact (Nat.log2_lt nz).mp (by dsimp [m]; omega)
  have le : r ≤ m := by
    have := (Nat.le_log2 nz).mpr (show 2^(5*r) ≤ n from by rw [Nat.pow_mul]; exact big)
    dsimp [m]; omega
  have scale : 58*K * 29^m < 32^m := by
    obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le le
    rw [eq, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right overtakes (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have count := Nat.le_trans (edits_mono bad _ _ (Nat.le_of_lt high))
    (edits_bound bad (m+1) (fun p _ => clear p))
  have other : 27^(m+1) ≤ 29^(m+1) := Nat.pow_le_pow_left (by decide) _
  rw [Nat.pow_succ 29] at count other
  calc
    _ ≤ K * (58 * 29^m) := Nat.mul_le_mul_left _ (by omega)
    _ = 58*K * 29^m := by ac_rfl
    _ < 32^m := scale
    _ ≤ n := low

/-- Count odd inputs along the modified trajectory, including time zero. -/
def count (bad : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => count bad n t + CollatzUnitGuard.run bad budget n t % 2

def Returns (bad : Nat → Bool) : Prop :=
  ∀ n : Nat, 1 < n → ∃ j, 0 < j ∧ 13 * count bad n j ≤ 7*j

def ShortReturns (bad : Nat → Bool) : Prop :=
  ∀ n : Nat, 1 < n → ∃ j, 0 < j ∧ j ≤ 13 * (n * budget n) + 2 ∧
    13 * count bad n j ≤ 7*j

private theorem after_one (bad : Nat → Bool) (n t : Nat)
    (hit : CollatzUnitGuard.run bad budget n t = 1) (q : Nat) :
    CollatzUnitGuard.run bad budget n (t+2*q) = 1 ∧
      count bad n (t+2*q) = count bad n t + q := by
  induction q with
  | zero => simpa using hit
  | succ q ih =>
    let j := t+2*q
    have atOne : CollatzUnitGuard.run bad budget n j = 1 := ih.1
    have atTwo : CollatzUnitGuard.run bad budget n (j+1) = 2 := by
      rw [CollatzUnitGuard.run_add, atOne]; rfl
    have next : CollatzUnitGuard.run bad budget n (j+2) = 1 := by
      rw [CollatzUnitGuard.run_add, atOne]
      change CollatzUnitGuard.guarded bad budget 2 = 1
      exact CollatzUnitGuard.guarded_even bad budget 2 (by decide)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨next, ?_⟩
    change count bad n (j+2) = _
    rw [count, count, atOne, atTwo]
    have : count bad n j = count bad n t + q := ih.2
    omega

private theorem short_of_clean (bad : Nat → Bool) (clean : ∀ p, bad p = false) :
    ShortReturns bad := by
  intro n hn
  obtain ⟨t, time, hit⟩ := CollatzUnitGuard.clean_time_bound bad budget monotone clean n (by omega)
  rw [Nat.max_eq_right (show 2 ≤ budget n by unfold budget; omega)] at time
  have le : count bad n t ≤ t := by
    clear hit time
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [count]; omega
  refine ⟨t+2*(6*t+1), by omega, by omega, ?_⟩
  rw [(after_one bad n t hit (6*t+1)).2]
  omega

theorem returns_iff (bad : Nat → Bool) : Returns bad ↔ ∀ p, bad p = false := by
  constructor
  · intro ret p
    apply Bool.eq_false_iff.mpr
    intro hit
    let y := 2 * 2^p + 1
    have pos := Nat.two_pow_pos p
    have odds (i : Nat) : CollatzUnitGuard.run bad budget y i % 2 = 1 :=
      (CollatzUnitGuard.bad_orbit bad budget p y hit (by unfold y; omega)
        (by unfold y; omega) (by unfold y; omega) i).2
    have all (t : Nat) : count bad y t = t := by
      induction t with
      | zero => rfl
      | succ t ih => rw [count, odds, ih]
    obtain ⟨j, hj, low⟩ := ret y (by unfold y; omega)
    rw [all] at low
    omega
  · intro clean n hn
    obtain ⟨j, pos, _, low⟩ := short_of_clean bad clean n hn
    exact ⟨j, pos, low⟩

/-- Even a predetermined bound on the return time retains exactly
the same logical content. -/
theorem short_returns_iff (bad : Nat → Bool) :
    ShortReturns bad ↔ ∀ p, bad p = false := by
  constructor
  · intro short
    apply (returns_iff bad).mp
    intro n hn
    obtain ⟨j, pos, _, low⟩ := short n hn
    exact ⟨j, pos, low⟩
  · exact short_of_clean bad

/-- In the intended interpretation the premises about syntax refer to
PA. This result combines an actual statement about the trajectory and
a separate, syntactic statement about its arithmetization M. The
internal proof of the arithmetic reduction is an explicit hypothesis. -/
theorem rosser_machine {S : Type} (P : System S) (R M : S)
    (cons : P.Consistent) (data : RosserData P R)
    (link : P.Equiv M (data.arith.cover R (P.neg R))) :
    let bad := P.bad R
    (∀ n, 0 < n → ∃ t ≤ n * budget n, CollatzUnitGuard.run bad budget n t = 1) ∧
    ShortReturns bad ∧
    (∀ K, ∃ N, ∀ n ≥ N, K * edits bad n < n) ∧
    CollatzDyadicGuard.Halts (CollatzDyadicGuard.guarded false bad) ∧
    P.Independent M := by
  have clear := no_bad P R cons data
  refine ⟨?_, (short_returns_iff _).mpr clear, density_zero _ clear,
    (CollatzDyadicGuard.halts_baseline_iff _).mpr clear, independent_of_cover P R M cons data link⟩
  intro n pos
  have bound := CollatzUnitGuard.clean_time_bound _ _ monotone clear n pos
  rwa [Nat.max_eq_right (show 2 ≤ budget n by unfold budget; omega)] at bound

/-- The exact baseline removes all edits in the standard model. Its
termination statement still contains the original Collatz conjecture. -/
theorem exact_boundary {S : Type} (P : System S) (R : S)
    (cons : P.Consistent) (data : RosserData P R) :
    CollatzDyadicGuard.guarded true (P.bad R) = step ∧
    (CollatzDyadicGuard.Halts (CollatzDyadicGuard.guarded true (P.bad R)) ↔
      ∀ n, 0 < n → ∃ t, iterate n t = 1) := by
  have clear := no_bad P R cons data
  refine ⟨CollatzDyadicGuard.guarded_clear true _ clear, ?_⟩
  rw [CollatzDyadicGuard.halts_exact_iff]
  exact ⟨And.left, fun h => ⟨h, clear⟩⟩

/-- Every register table can be embedded with arbitrarily small
exceptional fraction, while retaining every halving and the 1,2 cycle.
The source must have a halt at label zero. No hypothesis on the other
labels or on the halting behavior of the source is needed. -/
theorem sparse_register_machine (D : Nat) (program : Nat → CollatzRegisterTable.Instr)
    (pos : 0 < D) (stop : program 0 = .halt) (K : Nat) :
    let g := CollatzRegisterTable.step D program
    ∃ m, 0 < m ∧ K * (exceptions m).length < size m ∧
      (∃ d, Table (wrap m g) d) ∧
      (∀ n, wrap m g (2*n) = n) ∧ wrap m g 1 = 2 ∧
      (∀ n, wrap m g n ≠ step n → n % size m ∈ exceptions m) ∧
      (Total (wrap m g) ↔ ∀ q, Hits g q 0) := by
  obtain ⟨m, hm, fraction⟩ := arbitrarily_close K
  obtain ⟨d, table⟩ := CollatzRegisterTable.is_table D program pos
  exact ⟨m, hm, fraction, ⟨_, table_wrap m _ hm d table⟩, even_exact _ _,
    (one_two _ _ hm (CollatzRegisterTable.step_zero D program stop)).1,
    changed_row _ _, total_iff _ _ hm⟩

/-- The relative frequency of changed inputs tends to zero. -/
def DenseAgreement (f : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ N : Nat, ∀ n ≥ N,
    K * ((List.range n).filter (fun i => decide (f i ≠ step i))).length < n

/-- A set of density one meets every infinite arithmetic progression. -/
private theorem meets (f : Nat → Nat) (dense : DenseAgreement f)
    (a d : Nat) (pos : 0 < d) : ∃ q, f (a+d*q) = step (a+d*q) := by
  classical
  by_cases yes : ∃ q, f (a+d*q) = step (a+d*q)
  · exact yes
  let D := d*(a+1)
  let p := fun i => decide (f i ≠ step i)
  have width : a < D := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ pos)
  have lower (t : Nat) : t ≤ ((List.range (D*t)).filter p).length := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append]
      have mem : D*t+a ∈ ((List.range D).map (fun i => D*t+i)).filter p := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, List.mem_range.mpr width, rfl⟩, ?_⟩
        apply decide_eq_true
        intro eq
        exact yes ⟨(a+1)*t, by rw [← Nat.mul_assoc, Nat.add_comm a]; exact eq⟩
      have := List.length_pos_of_mem mem
      omega
  obtain ⟨N, bound⟩ := dense D
  have le : N ≤ D*N := Nat.le_mul_of_pos_left N (by omega)
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left D (lower N)) (bound _ le)).elim

/-- Continuity at ordinary nonnegative integers suffices. The number
of input bits allowed to determine k output bits can depend on x. -/
theorem dyadic_rigidity (f : Nat → Nat) (dense : DenseAgreement f)
    (localBits : ∀ x k : Nat, ∃ h : Nat, ∀ q : Nat, f (x+2^h*q) % 2^k = f x % 2^k) :
    f = step := by
  funext x
  let k := f x + step x
  obtain ⟨h, stable⟩ := localBits x k
  obtain ⟨q, same⟩ := meets f dense x (2^(k+1+h)) (Nat.two_pow_pos _)
  have left := stable (2^(k+1)*q)
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm h, same] at left
  have right : step (x+2^(k+1+h)*q) % 2^k = step x % 2^k := by
    rw [Nat.pow_add, Nat.pow_succ', Nat.mul_assoc 2, Nat.mul_assoc 2,
      step_add_two_mul, Nat.mul_assoc (2^k), Nat.mul_left_comm (stepScale x) (2^k),
      Nat.add_mul_mod_self_left]
  have lt : k < 2^k := Nat.lt_two_pow_self
  have small₁ : f x < 2^k := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lt
  have small₂ : step x < 2^k := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) lt
  rw [right, Nat.mod_eq_of_lt small₂, Nat.mod_eq_of_lt small₁] at left
  exact left.symm

/-- A single fixed finite affine table cannot hide even one exceptional
input inside a set of density zero, regardless of its modulus. -/
theorem table_rigidity (f : Nat → Nat) (d : Nat) (table : Table f d)
    (dense : DenseAgreement f) : f = step := by
  funext x
  obtain ⟨b,c,row⟩ := table.2 (x%d) (Nat.mod_lt _ table.1)
  have slope (q : Nat) : f (x+2*d*q) = f x + (c*2)*q := by
    have eq : x%d + d*(x/d+2*q) = x+2*d*q := by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, ← Nat.mul_assoc, Nat.mul_comm d 2]
    have base := row (x/d)
    rw [Nat.mod_add_div] at base
    rw [← eq, row, base, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc c 2]
  have orig (q : Nat) : step (x+2*d*q) = step x + (stepScale x*d)*q := by
    rw [Nat.mul_assoc 2, step_add_two_mul, Nat.mul_assoc (stepScale x)]
  have pos : 0 < 2*d := Nat.mul_pos (by decide) table.1
  obtain ⟨i, hi⟩ := meets f dense x (2*d) pos
  obtain ⟨j, hj⟩ := meets f dense (x+2*d*(i+1)) (2*d) pos
  rw [slope, orig] at hi
  rw [Nat.add_assoc x, ← Nat.mul_add, slope, orig] at hj
  have eq : c*2 = stepScale x*d := by
    rw [Nat.mul_add (c*2) (i+1), Nat.mul_add (stepScale x*d) (i+1),
      Nat.mul_succ (c*2) i, Nat.mul_succ (stepScale x*d) i] at hj
    rcases Nat.lt_trichotomy (c*2) (stepScale x*d) with lt | eq | gt
    · have := Nat.mul_le_mul_right j (Nat.le_of_lt lt)
      omega
    · exact eq
    · have := Nat.mul_le_mul_right j (Nat.le_of_lt gt)
      omega
  rw [eq] at hi
  exact Nat.add_right_cancel hi


/-- Specification of a checker with a distinguished restart label.
The index z can include a passive cofactor as well as a proof number.
The construction of a program satisfying these conditions is external. -/
structure Restart (g : Nat → Nat) (bad : Nat → Bool) where
  head : Nat → Nat
  input : Nat → Nat
  fixed : g 0 = 0
  positive : ∀ z, 0 < head z
  covers : ∀ p, ∃ z, input z = p
  enters : ∀ x, Hits g x 0 ∨ ∃ z, Hits g x (head z)
  accepts : ∀ z, bad (input z) = false → Hits g (head z) 0
  restarts : ∀ z, bad (input z) = true → ∃ t, 0 < t ∧ run g (head z) t = head z

private theorem fixed_run {g : Nat → Nat} (fixed : g 0 = 0) (i : Nat) :
    run g 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run, fixed, ih]

private theorem repeat_lap {g : Nat → Nat} (x t : Nat) (lap : run g x t = x)
    (k : Nat) : run g x (t*k) = x := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ, run_add, ih, lap]

variable {g : Nat → Nat} {bad : Nat → Bool}

/-- The machine built from a restarting checker repeats from every
positive input regardless of whether there is a bad code. -/
theorem restart_repeats (m : Nat) (hm : 0 < m) (r : Restart g bad) (x : Nat) (pos : 0 < x) :
    Repeats (wrap m g) x := by
  apply repeats_of_source m g hm _ x pos
  intro q
  have stopped : Hits g q 0 → Repeats g q := by
    rintro ⟨t, done⟩
    exact ⟨t, t+1, by omega, by rw [run_add, done, fixed_run r.fixed]⟩
  rcases r.enters q with hit | ⟨z, t, enter⟩
  · exact stopped hit
  cases h : bad (r.input z) with
  | false =>
    obtain ⟨u, finish⟩ := r.accepts z h
    exact stopped ⟨t+u, by rw [run_add, enter, finish]⟩
  | true =>
    obtain ⟨u, later, lap⟩ := r.restarts z h
    exact ⟨t, t+u, by omega, by rw [run_add, enter, lap]⟩

theorem restart_total_iff (m : Nat) (hm : 0 < m) (r : Restart g bad) :
    Total (wrap m g) ↔ ∀ p, bad p = false := by
  rw [total_iff _ _ hm]
  constructor
  · intro all p
    obtain ⟨z, eq⟩ := r.covers p
    apply Bool.eq_false_iff.mpr
    intro badp
    obtain ⟨u, later, lap⟩ := r.restarts z (by rwa [eq])
    obtain ⟨t, hit⟩ := all (r.head z)
    have back := repeat_lap _ _ lap t
    have le : t ≤ u*t := Nat.le_mul_of_pos_left _ later
    obtain ⟨d, split⟩ := Nat.exists_eq_add_of_le le
    rw [split, run_add, hit, fixed_run r.fixed] at back
    have := r.positive z
    omega
  · intro clear x
    rcases r.enters x with hit | ⟨z, t, enter⟩
    · exact hit
    · obtain ⟨u, finish⟩ := r.accepts z (clear _)
      exact ⟨t+u, by rw [run_add, enter, finish]⟩

theorem restart_cycles_iff (m : Nat) (hm : 0 < m) (r : Restart g bad) :
    (∀ y p, 0 < y → 0 < p → run (wrap m g) y p = y → Hits (wrap m g) y 1) ↔
      ∀ p, bad p = false := by
  rw [cycles_iff _ (wrap_pos m g) (restart_repeats m hm r), restart_total_iff m hm r]

/-- The finite-table result, conditional on a compiled checker with the
restart specification. The period, the exception bound, termination and
eventual repetition all concern the very same map F. -/
theorem finite_table_reduction (D : Nat) (program : Nat → CollatzRegisterTable.Instr)
    (pos : 0 < D) (stop : program 0 = .halt) (K : Nat)
    (r : Restart (CollatzRegisterTable.step D program) bad) :
    ∃ m, 0 < m ∧ K * (exceptions m).length < size m ∧
      ∃ F : Nat → Nat, (∃ d, Table F d) ∧
        (∀ n, F (2*n) = n) ∧ F 1 = 2 ∧
        (∀ n, F n ≠ step n → n % size m ∈ exceptions m) ∧
        (∀ x, 0 < x → Repeats F x) ∧
        (Total F ↔ ∀ p, bad p = false) ∧
        ((∀ y p, 0 < y → 0 < p → run F y p = y → Hits F y 1) ↔ ∀ p, bad p = false) := by
  obtain ⟨m, hm, frac, table, even, one, rare, _⟩ := sparse_register_machine D program pos stop K
  exact ⟨m, hm, frac, wrap m (CollatzRegisterTable.step D program), table, even, one, rare,
    restart_repeats m hm r, restart_total_iff m hm r, restart_cycles_iff m hm r⟩

end CollatzIndependence
