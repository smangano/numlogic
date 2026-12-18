import CollatzTwoUnit

/-!
# How much of a single trajectory fits below a ternary cutoff?

At odd times, the previous k gaps fix the last k ternary digits of
the current state. This is a statement about support (order-zero
Rényi entropy). There is no independence or sampling hypothesis.
It applies to both surviving machines, even when the gaps exceed two.
-/

namespace CollatzTernaryHistory

open CollatzDescent CollatzDyadicGuard CollatzTwoUnit

def machine (g : Bool) := if g then neighbor else step

def offset (g : Bool) (a : Nat) : Nat :=
  if g && a == 1 then 5 else 1

/-- y records the odd states, a the numbers of shortcut clocks between
successive odd states. The segment has n gaps and n+1 odd states. -/
structure Trace (g : Bool) (y a : Nat → Nat) (n : Nat) : Prop where
  odd : ∀ i ≤ n, y i % 2 = 1
  pos : ∀ i < n, 0 < a i
  link : ∀ i < n, 2^(a i) * y (i+1) = 3 * y i + offset g (a i)

def clocks (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => clocks a i + a i

def Distinct (y : Nat → Nat) (n : Nat) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, y i = y j → i = j

private theorem run_add (f : Nat → Nat) (x t u : Nat) :
    run f x (t+u) = run f (run f x t) u := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, ih]; rfl

private theorem halves (g : Bool) (x k : Nat) :
    run (machine g) (2^k * x) k = x := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have even (z : Nat) : machine g (2*z) = z := by
      cases g
      · simp [machine, step]
      · exact neighbor_spec.2.1 z
    rw [Nat.pow_succ', Nat.mul_assoc, run, even, ih]

theorem odd_step (g : Bool) (x z b : Nat) (hx : x%2 = 1) (hz : z%2 = 1)
    (pos : 0 < b) (link : 2^b*z = 3*x + offset g b) :
    run (machine g) x b = z := by
  cases b with
  | zero => omega
  | succ b =>
    have first : machine g x = 2^b*z := by
      cases b with
      | zero =>
        cases g <;> simp [machine, offset, step, neighbor, hx] at link ⊢
        all_goals first | omega | split <;> omega
      | succ b =>
        rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at link
        have off : offset g (b+2) = 1 := by simp [offset]
        rw [off] at link
        have row : x%4 ≠ 3 := by omega
        cases g <;> simp [machine, neighbor, step, hx, row, Nat.pow_succ', Nat.mul_assoc] <;> omega
    rw [run, first, halves]

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

/-- The algebraic trace is a trace of the project's actual shortcut. -/
theorem Trace.realize (h : Trace g y a n) (i : Nat) (le : i ≤ n) :
    run (machine g) (y 0) (clocks a i) = y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [clocks, run_add, ih (by omega)]
    exact odd_step g _ _ _ (h.odd i (by omega)) (h.odd _ le) (h.pos i le) (h.link i le)

/-- Division by 2 is invertible at any ternary precision. -/
private def inv (k : Nat) := (3^k+1)/2

private theorem invert (k : Nat) : 2 * inv k = 1+3^k := by
  have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
  unfold inv
  omega

/-- Add one new ternary digit. Only the previous k digits are read. -/
def push (g : Bool) (k b r : Nat) : Nat :=
  (inv (k+1)^b * (3*r + offset g b)) % 3^(k+1)

private theorem undo (k b z : Nat) :
    (inv k ^ b * (2^b * z)) % 3^k = z % 3^k := by
  rw [← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm (inv k), invert]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul, Nat.one_mul,
      Nat.add_mul_mod_self_left, ih]

theorem Trace.push_step (h : Trace g y a n) (k i : Nat) (hi : i < n) :
    push g k (a i) (y i % 3^k) = y (i+1) % 3^(k+1) := by
  have low : (3*(y i%3^k)) % 3^(k+1) = (3*y i) % 3^(k+1) := by
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨y i/3^k, 0, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero, Nat.pow_succ', Nat.mul_comm (y i/3^k),
        Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.add_zero]
  unfold push
  rw [← Nat.mul_mod_mod, Nat.add_mod_eq_add_mod_right _ low, Nat.mul_mod_mod,
      ← h.link i hi, undo]

/-- A history is read newest gap first. -/
def history (a : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => a (i-1) :: history a (i-1) k

def decode (g : Bool) : List Nat → Nat
  | [] => 0
  | b :: bs => push g bs.length b (decode g bs)

theorem history_length (a : Nat → Nat) (i k : Nat) : (history a i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [history, ih]

theorem Trace.digits (h : Trace g y a n) (i k : Nat) (lo : k ≤ i) (hi : i ≤ n) :
    decode g (history a i k) = y i % 3^k := by
  induction k generalizing i with
  | zero => simp [history, decode, Nat.mod_one]
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [history, Nat.add_sub_cancel, decode, history_length,
        ih i (by omega) (by omega)]
      exact h.push_step _ _ hi

theorem size_of_subset (xs ys : List Nat) (distinct : xs.Nodup)
    (inside : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp distinct
    have mem := inside List.mem_cons_self
    have sub : xs ⊆ ys.erase x := by
      intro z hz
      have ne : z ≠ x := fun eq => absent (eq ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (inside (List.mem_cons_of_mem _ hz))
    have bound := ih _ rest sub
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- Any collection of distinct visit times below 3^k has cardinality
at most k plus the number of possible histories there. No restrictions
are placed on histories ending above the cutoff. -/
theorem Trace.visits (h : Trace g y a n) (different : Distinct y n)
    (k : Nat) (times : List Nat) (unique : times.Nodup)
    (small : ∀ i ∈ times, i ≤ n ∧ y i < 3^k)
    (words : List (List Nat)) (allowed : ∀ i ∈ times, k ≤ i → history a i k ∈ words) :
    times.length ≤ k + words.length := by
  let cover := ((List.range k).map y) ++ (words.map (decode g))
  have sub : times.map y ⊆ cover := by
    intro z hz
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
    by_cases lo : k ≤ i
    · obtain ⟨hi, lt⟩ := small i mem
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, allowed i mem lo,
        (h.digits i k lo hi).trans (Nat.mod_eq_of_lt lt)⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
  have nd : (times.map y).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ unique
    intro i j hi hj ne eq
    exact ne (different i (small i hi).1 j (small j hj).1 eq)
  simpa [cover] using size_of_subset _ _ nd sub

/-! ## Recovering a short word from its endpoint -/

private theorem strip {x z k : Nat}
    (eq : (3*x+1)%3^(k+1) = (3*z+1)%3^(k+1)) : x%3^k = z%3^k := by
  obtain ⟨p,q,h⟩ := Nat.mod_eq_mod_iff.mp eq
  rw [Nat.pow_succ', Nat.mul_left_comm p, Nat.mul_left_comm q] at h
  exact Nat.mod_eq_mod_iff.mpr ⟨p,q,by omega⟩

private theorem terminal {x z i j k : Nat} (a b : Nat)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (u : 2^a*i = 3*x+1) (v : 2^b*j = 3*z+1)
    (eq : i%3^(k+1) = j%3^(k+1)) :
    a = b ∧ x%3^k = z%3^k := by
  have low : i%3 = j%3 := by
    have d : 3 ∣ 3^(k+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
    rw [← Nat.mod_mod_of_dvd i d, eq, Nat.mod_mod_of_dvd _ d]
  have same : a = b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> omega
  subst b
  refine ⟨rfl, strip ?_⟩
  rw [← u, ← v, ← Nat.mul_mod_mod, eq, Nat.mul_mod_mod]

/-- On T two short histories have the same last k trits exactly
when the k gaps agree. Unequal starting or ending indices are allowed. -/
theorem short_digits_iff {z b : Nat → Nat} {m : Nat}
    (hy : Trace false y a n) (hz : Trace false z b m)
    (ay : ∀ i < n, a i = 1 ∨ a i = 2) (az : ∀ j < m, b j = 1 ∨ b j = 2)
    (i j k : Nat) (li : k ≤ i) (lj : k ≤ j) (hi : i ≤ n) (hj : j ≤ m) :
    y i % 3^k = z j % 3^k ↔ history a i k = history b j k := by
  constructor
  · intro eq
    induction k generalizing i j with
    | zero => rfl
    | succ k ih =>
      cases i with
      | zero => omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          obtain ⟨last, prev⟩ := terminal (a i) (b j) (ay i hi) (az j hj)
            (x := y i) (z := z j) (hy.link i hi) (hz.link j hj) eq
          simp only [history, Nat.add_sub_cancel, last, ih i j (by omega) (by omega)
            (by omega) (by omega) prev]
  · intro same
    rw [← hy.digits i k li hi, same, hz.digits j k lj hj]

/-- At paired endpoints Y=3y−2 the extra ternary digit carries
exactly the same information. This holds independently of the paths. -/
theorem paired_digits_iff (x y X Y k : Nat) (h : X+2=3*x) (h' : Y+2=3*y) :
    X%3^(k+1) = Y%3^(k+1) ↔ x%3^k = y%3^k := by
  rw [Nat.mod_eq_mod_iff, Nat.mod_eq_mod_iff, Nat.pow_succ']
  constructor <;> rintro ⟨p,q,e⟩ <;> refine ⟨p,q,?_⟩
  · rw [Nat.mul_left_comm p, Nat.mul_left_comm q] at e
    omega
  · rw [Nat.mul_left_comm p, Nat.mul_left_comm q]
    omega

end CollatzTernaryHistory
