import CollatzHankelBox

/-!
# An integer obstruction to a large shortcut endpoint

Clear the moving denominators of either machine to get v(i+1) = 3 v(i) + b(i).
A recurrence on b then gives a multiple of 2^N in a short linear combination
of the initial v's. If this combination vanishes, evaluating the recurrence
at 3 bounds the endpoint, unless synthetic division gives a smaller relation.
All estimates use integer arithmetic.
-/

namespace CollatzHankelGrowth

open CollatzDescent CollatzDyadicGuard CollatzTwoUnit CollatzTernaryHistory CollatzHankelBox

/-- Weighted coefficient size, with the constant term first. -/
def weight : List Int → Nat
  | [] => 0
  | c :: p => c.natAbs + 6 * weight p

def value : List Int → Int
  | [] => 0
  | c :: p => c + 3 * value p

/-- Quotient by X-3. A trailing zero keeps the window length fixed. -/
def quotient : List Int → List Int
  | [] => []
  | _ :: p => value p :: quotient p

theorem division_bound (p : List Int) :
    (value p).natAbs + 3 * weight (quotient p) ≤ weight p := by
  induction p with
  | nil => simp [weight, value, quotient]
  | cons c p ih =>
    have h := Int.natAbs_add_le c (3 * value p)
    rw [Int.natAbs_mul, show (3 : Int).natAbs = 3 by decide] at h
    simp only [weight, quotient, value]
    omega

private theorem division_zero (p : List Int) (root : value p = 0)
    (zero : weight (quotient p) = 0) : weight p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [quotient, weight] at zero
    have v := Int.natAbs_eq_zero.mp (show (value p).natAbs = 0 by omega)
    simp only [value, v, Int.mul_zero, Int.add_zero] at root
    simp [weight, root, ih v (by omega)]

theorem weight_bounds (p : List Int) (d : Nat) (len : p.length ≤ d+1) :
    mass p ≤ weight p ∧ weight p ≤ 6^d * mass p := by
  induction p generalizing d with
  | nil => simp [weight, mass]
  | cons c p ih =>
    cases d with
    | zero =>
      have hp : p = [] := by simpa using len
      simp [hp, weight, mass]
    | succ d =>
      obtain ⟨lo, hi⟩ := ih d (by simpa using len)
      have power : 1 ≤ 6^(d+1) := Nat.one_le_pow _ _ (by decide)
      simp only [weight, mass, Nat.mul_add]
      refine ⟨by omega, Nat.add_le_add (Nat.le_mul_of_pos_left _ power) ?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hi

/-- A polynomial in the forward shift, applied at time i. -/
def applyAt (p : List Int) (f : Nat → Nat) (i : Nat) : Int :=
  dot p (fun j => f (i+j))

private theorem cons_at (c : Int) (p : List Int) (f : Nat → Nat) (i : Nat) :
    applyAt (c :: p) f i = c * (f i : Int) + applyAt p f (i+1) := by
  simp only [applyAt, dot, Nat.add_zero, Nat.add_succ, Nat.succ_add]

theorem at_bound (p : List Int) (f : Nat → Nat) (i L : Nat)
    (cap : ∀ j, f (i+j) ≤ 6^j * L) :
    (applyAt p f i).natAbs ≤ weight p * L := by
  induction p generalizing i L with
  | nil => simp [applyAt, dot, weight]
  | cons c p ih =>
    have head : f i ≤ L := by simpa using cap 0
    have tail := ih (i+1) (6*L) (by
      intro j
      rw [Nat.add_right_comm, ← Nat.mul_assoc, ← Nat.pow_succ]
      exact cap (j+1))
    rw [cons_at, weight, Nat.add_mul, Nat.mul_comm 6 (weight p), Nat.mul_assoc]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ head) tail

variable {v b : Nat → Nat}

private theorem at_step (link : ∀ i, v (i+1) = 3*v i + b i)
    (p : List Int) (i : Nat) :
    applyAt p v (i+1) = 3 * applyAt p v i + applyAt p b i := by
  induction p generalizing i with
  | nil => simp [applyAt, dot]
  | cons c p ih =>
    rw [cons_at, cons_at, cons_at, ih, link, Int.natCast_add, Int.natCast_mul,
        show ((3 : Nat) : Int) = 3 by rfl, Int.mul_add c, Int.mul_left_comm c 3,
        Int.mul_add 3]
    omega

private theorem at_division (link : ∀ i, v (i+1) = 3*v i + b i)
    (p : List Int) (i : Nat) :
    applyAt p v i = value p * (v i : Int) + applyAt (quotient p) b i := by
  induction p generalizing i with
  | nil => simp [applyAt, dot, value, quotient]
  | cons c p ih =>
    rw [cons_at, ih, link, Int.natCast_add, Int.natCast_mul,
        show ((3 : Nat) : Int) = 3 by rfl, Int.mul_add, Int.mul_left_comm (value p) 3,
        quotient, cons_at, value, Int.add_mul, Int.mul_assoc]
    omega

private theorem at_dvd (p : List Int) (f : Nat → Nat) (i k : Nat)
    (divides : ∀ j, k ∣ f (i+j)) :
    (k : Int) ∣ applyAt p f i := by
  induction p generalizing i with
  | nil => exact Int.dvd_zero _
  | cons c p ih =>
    rw [cons_at]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (divides 0)))
      (ih (i+1) (fun j => by rw [Nat.add_right_comm]; exact divides (j+1)))

/-- On an annihilated interval, a polynomial in the scaled states grows
exactly by powers of three. Its final value is also divisible by 2^N. -/
theorem vanishing (link : ∀ i, v (i+1) = 3*v i + b i)
    (p : List Int) (N : Nat) (ann : ∀ i < N, applyAt p b i = 0)
    (divides : ∀ j, 2^N ∣ v (N+j)) (small : (applyAt p v 0).natAbs < 2^N) :
    ∀ i ≤ N, applyAt p v i = 0 := by
  have grow (i : Nat) (hi : i ≤ N) :
      applyAt p v i = ((3^i : Nat) : Int) * applyAt p v 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [at_step link, ann i hi, Int.add_zero, ih (by omega), Nat.pow_succ',
          Int.natCast_mul, Int.mul_assoc]
      rfl
  have div := at_dvd p v N (2^N) divides
  rw [grow N (Nat.le_refl _), Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at div
  have cop : Nat.Coprime (2^N) (3^N) := Nat.Coprime.pow N N (by decide)
  have zero := Int.natAbs_eq_zero.mp
    (Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left div) small)
  intro i hi
  rw [grow i hi, zero, Int.mul_zero]

/-- Core finite obstruction. The last two bounds are used at different
ends of the interval. No infinite series or assumption on the middle is needed. -/
theorem no_relation (link : ∀ i, v (i+1) = 3*v i + b i)
    (N X Z : Nat) (divides : ∀ j, 2^N ∣ v (N+j))
    (start : ∀ j, v (0+j) ≤ 6^j * X)
    (finish : ∀ j, b (N+j) ≤ 6^j * (5*Z))
    (p : List Int) (pos : 0 < weight p) (ann : ∀ i < N, applyAt p b i = 0)
    (small : weight p * X < 2^N) (large : 5 * weight p * Z < 3 * v N) :
    False := by
  have zero := vanishing link p N ann divides
    (Nat.lt_of_le_of_lt (at_bound p v 0 X start) small)
  have estimate := division_bound p
  have root : value p = 0 := by
    by_cases h : value p = 0
    · exact h
    have hpos := Int.natAbs_pos.mpr h
    have eq := zero N (Nat.le_refl _)
    rw [at_division link] at eq
    have same : value p * (v N : Int) = -applyAt (quotient p) b N := by omega
    have size := congrArg Int.natAbs same
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at size
    have le : v N ≤ weight (quotient p) * (5*Z) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ hpos)
        (size ▸ at_bound (quotient p) b N (5*Z) finish)
    have upper := Nat.mul_le_mul_right (5*Z) (show 3*weight (quotient p) ≤ weight p by omega)
    rw [Nat.mul_assoc, Nat.mul_left_comm (weight p) 5, ← Nat.mul_assoc 5] at upper
    omega
  have decrease : weight (quotient p) < weight p := by omega
  have next : 0 < weight (quotient p) := by
    by_cases h : weight (quotient p) = 0
    · have := division_zero p root h
      omega
    omega
  apply no_relation link N X Z divides start finish (quotient p) next
  · intro i hi
    have at_i := zero i (by omega)
    rwa [at_division link, root, Int.zero_mul, Int.zero_add] at at_i
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt decrease)) small
  · exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt decrease))) large
termination_by weight p

/-- One clock contributes a factor of two and, on even input, another
factor of three. Then the linear part of the scaled orbit is always 3. -/
def factor (y : Nat) := if y % 2 = 0 then 6 else 2

def digit (g : Bool) (y : Nat) : Nat :=
  if y % 2 = 0 then 0 else if g && y%4 == 3 then 5 else 1

def state (g : Bool) (x : Nat) := run (machine g) x

def scale (g : Bool) (x : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => factor (state g x i) * scale g x i

def lifted (g : Bool) (x i : Nat) := scale g x i * state g x i
def forcing (g : Bool) (x i : Nat) := scale g x i * digit g (state g x i)

private theorem next (g : Bool) (x i : Nat) :
    state g x (i+1) = machine g (state g x i) := by
  unfold state
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (machine g x)

private theorem digit_bounds (g : Bool) (y : Nat) : digit g y ≤ 5 ∧ digit g y ≤ 3*y := by
  simp only [digit, Bool.and_eq_true, beq_iff_eq]
  split <;> try split
  all_goals omega

private theorem one_step (g : Bool) (y : Nat) :
    factor y * machine g y = 3*y + digit g y := by
  cases g <;> simp [machine, step, neighbor, digit, factor] <;>
    split <;> (repeat' first | omega | split)

theorem lifted_step (g : Bool) (x i : Nat) :
    lifted g x (i+1) = 3 * lifted g x i + forcing g x i := by
  unfold lifted forcing
  rw [scale, next, Nat.mul_comm (factor _), Nat.mul_assoc, one_step, Nat.mul_add,
      Nat.mul_left_comm _ 3]

private theorem initial_bound (g : Bool) (x j : Nat) : lifted g x (0+j) ≤ 6^j*x := by
  rw [Nat.zero_add]
  induction j with
  | zero => simp [lifted, scale, state, run]
  | succ j ih =>
    have e : forcing g x j ≤ 3 * lifted g x j := by
      unfold forcing lifted
      rw [Nat.mul_left_comm 3]
      exact Nat.mul_le_mul_left _ (digit_bounds _ _).2
    rw [lifted_step, Nat.pow_succ', Nat.mul_assoc]
    omega

theorem scale_pos (g : Bool) (x i : Nat) : 0 < scale g x i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    rw [scale]
    exact Nat.mul_pos (by unfold factor; split <;> decide) ih

theorem scale_dvd (g : Bool) (x i : Nat) : 2^i ∣ scale g x i := by
  induction i with
  | zero => exact Nat.dvd_refl 1
  | succ i ih =>
    rw [scale, Nat.pow_succ']
    exact Nat.mul_dvd_mul (by unfold factor; split <;> decide) ih

theorem scale_interval (g : Bool) (x i j : Nat) :
    scale g x i ∣ scale g x (i+j) ∧ scale g x (i+j) ≤ 6^j * scale g x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, scale, Nat.pow_succ', Nat.mul_assoc]
    exact ⟨Nat.dvd_mul_left_of_dvd ih.1 _, Nat.mul_le_mul
      (by unfold factor; split <;> decide) ih.2⟩

private theorem forcing_bound (g : Bool) (x i j : Nat) :
    forcing g x (i+j) ≤ 6^j * (5 * scale g x i) := by
  unfold forcing
  rw [Nat.mul_comm 5, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (scale_interval _ _ _ _).2 (digit_bounds _ _).1

/-- A fixed seed has only finitely many bits. Once 2^N exceeds the seed
times the weighted size of a relation, that relation caps the endpoint. -/
theorem endpoint (g : Bool) (x N : Nat) (p : List Int)
    (pos : 0 < weight p) (ann : ∀ i < N, applyAt p (forcing g x) i = 0)
    (small : weight p * x < 2^N) :
    3 * state g x N ≤ 5 * weight p := by
  apply Nat.le_of_not_lt
  intro high
  apply no_relation (lifted_step g x) N x (scale g x N) _ (initial_bound g x)
    (forcing_bound g x N) p pos ann small
  · unfold lifted
    rw [Nat.mul_comm (scale g x N), ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right high (scale_pos _ _ _)
  · intro j
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right N j))
      (scale_dvd g x (N+j))) _

/-- Cancel the common factor in one Hankel row. -/
def row (g : Bool) (x i j : Nat) := forcing g x (i+j) / scale g x i

theorem row_spec (g : Bool) (x i j : Nat) :
    scale g x i * row g x i j = forcing g x (i+j) ∧ row g x i j ≤ 5 * 6^j := by
  have eq : scale g x i * row g x i j = forcing g x (i+j) :=
    Nat.mul_div_cancel' (Nat.dvd_mul_right_of_dvd (scale_interval g x i j).1 _)
  refine ⟨eq, Nat.le_of_mul_le_mul_left ?_ (scale_pos g x i)⟩
  rw [eq, Nat.mul_comm (scale _ _ _), Nat.mul_comm 5, Nat.mul_assoc]
  exact forcing_bound g x i j

private theorem dot_scaled (p : List Int) (f : Nat → Nat) (k : Nat) :
    dot p (fun j => k * f j) = (k : Int) * dot p f := by
  induction p generalizing f with
  | nil => simp [dot]
  | cons c p ih =>
    rw [dot, dot, Int.natCast_mul, Int.mul_left_comm c, Int.mul_add, ← ih]

theorem row_apply (g : Bool) (x i : Nat) (p : List Int) :
    applyAt p (forcing g x) i = (scale g x i : Int) * dot p (row g x i) := by
  rw [← dot_scaled]
  exact congrArg (dot p) (funext (fun j => (row_spec g x i j).1.symm))

/-- An elementary height bound for a short relation. -/
def budget (r : Nat) := 6^(2*r) * ((2*r+1) * ((2*r+1) * (5 * 6^(2*r)) + 1))

/-- Any r rows admit a common nonzero polynomial in 2r+1 columns. -/
theorem small_relation (g : Bool) (x r : Nat) (pick : Nat → Nat) :
    ∃ p : List Int, p.length = 2*r+1 ∧ 0 < weight p ∧ weight p ≤ budget r ∧
      ∀ i < r, applyAt p (forcing g x) (pick i) = 0 := by
  obtain ⟨p, len, pos, cap, zero⟩ := box r (5*6^(2*r)) (fun i => row g x (pick i))
    (fun i _ j hj => Nat.le_trans (row_spec _ _ _ _).2
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))))
  have w := weight_bounds p (2*r) (Nat.le_of_eq len)
  refine ⟨p, len, Nat.lt_of_lt_of_le pos w.1,
    Nat.le_trans w.2 (Nat.mul_le_mul_left _ cap), fun i hi => ?_⟩
  rw [row_apply, zero i hi, Int.mul_zero]

/-- A rank witness stated only in terms of integer linear relations.
For a rational matrix, any choice of rows spanning its row space works. -/
def Covers (b : Nat → Nat) (N r : Nat) (pick : Nat → Nat) : Prop :=
  ∀ p : List Int, p.length = 2*r+1 → (∀ i < r, applyAt p b (pick i) = 0) →
    ∀ i < N, applyAt p b i = 0

theorem cover_bound (g : Bool) (x N r : Nat) (pick : Nat → Nat)
    (span : Covers (forcing g x) N r pick) (small : budget r * x < 2^N) :
    3 * state g x N ≤ 5 * budget r := by
  obtain ⟨p, len, pos, cap, ann⟩ := small_relation g x r pick
  exact Nat.le_trans (endpoint g x N p pos (span p len ann)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) small)) (Nat.mul_le_mul_left 5 cap)

theorem recurrence_bound (g : Bool) (x N r : Nat)
    (recurs : Recurs (forcing g x) r (N + 2*r)) (small : budget r * x < 2^N) :
    3 * state g x N ≤ 5 * budget r := by
  apply cover_bound g x N r id _ small
  intro p len initial
  exact propagate _ r N p len recurs initial

private theorem width_factor (r : Nat) : 2*r+1 ≤ 3^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    omega

theorem budget_bits (r : Nat) : budget r ≤ 2^(14*r+3) := by
  let w := 2*r+1
  let a := 6^(2*r)
  have hw : 1 ≤ w := by unfold w; omega
  have ha : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
  have one := Nat.mul_le_mul hw ha
  have le : w * (5*a) + 1 ≤ 8*(w*a) := by
    rw [Nat.mul_left_comm w 5]
    omega
  calc
    budget r ≤ a * (w * (8*(w*a))) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left w le)
    _ = (a*w)*(a*w)*8 := by ac_rfl
    _ ≤ (a*3^r)*(a*3^r)*8 := by
      have h := Nat.mul_le_mul_left a (width_factor r)
      exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul h h)
    _ = ((6^2*3)*(6^2*3))^r * 8 := by
      unfold a
      rw [Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
    _ ≤ 2^(14*r+3) := by
      rw [Nat.pow_add, Nat.pow_mul]
      exact Nat.mul_le_mul_right 8 (Nat.pow_le_pow_left (by decide) r)

private theorem last_steps (g : Bool) (x i j : Nat) :
    state g x (i+j) ≤ 4^j * state g x i := by
  have each (y : Nat) : machine g y ≤ 4*y := by
    cases g <;> simp [machine, step, neighbor] <;> split <;> (repeat' first | omega | split)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, next, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans (each _) (Nat.mul_le_mul_left _ ih)

/-- Either the seed width already accounts for the horizon, or the
endpoint has at most 18r+5 bits. The recurrence may change at each n. -/
theorem bit_bound (g : Bool) (x n w r : Nat) (width : x < 2^w)
    (recurs : Recurs (forcing g x) r n) :
    n < 16*r + 3 + w ∨ state g x n < 2^(18*r+5) := by
  by_cases early : n < 16*r + 3 + w
  · exact Or.inl early
  right
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le (show 2*r ≤ n by omega)
  rw [Nat.add_comm] at hN
  subst n
  have small : budget r * x < 2^N := by
    calc
      _ ≤ 2^(14*r+3) * x := Nat.mul_le_mul_right _ (budget_bits r)
      _ < 2^(14*r+3) * 2^w := Nat.mul_lt_mul_of_pos_left width (Nat.two_pow_pos _)
      _ ≤ 2^N := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := recurrence_bound g x N r recurs small
  have b := budget_bits r
  have endpt : state g x N < 2^(14*r+3+2) := by
    rw [Nat.pow_add]
    have := Nat.two_pow_pos (14*r+3)
    omega
  calc
    _ ≤ 4^(2*r) * state g x N := last_steps g x N (2*r)
    _ < 4^(2*r) * 2^(14*r+3+2) := Nat.mul_lt_mul_of_pos_left endpt
      (Nat.pow_pos (by decide))
    _ = 2^(18*r+5) := by
      rw [show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega

/-- At any exponentially high endpoint, the recurrence order must grow
linearly with the horizon, even with no size limit on its coefficients. -/
theorem linear_order (g : Bool) (x n w r k : Nat) (width : x < 2^w) (hk : 0 < k)
    (high : 2^(n/k) ≤ state g x n) (recurs : Recurs (forcing g x) r n) :
    n < (18*r+5)*k + w := by
  rcases bit_bound g x n w r width recurs with short | low
  · have := Nat.le_mul_of_pos_right (18*r+5) hk
    omega
  · have lt : n/k < 18*r+5 := by
      apply Nat.lt_of_not_ge
      intro ge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
      omega
    have := (Nat.div_lt_iff_lt_mul hk).mp lt
    omega

/-- The rate may be arbitrarily small. A fixed positive exponential rate
can absorb a fixed multiplicative constant by increasing k. -/
def Sustained (g : Bool) (x : Nat) : Prop :=
  ∃ k > 0, ∃ start : Nat, ∀ n ≥ start, 2^(n/k) ≤ state g x n

/-- Sublinear order is required only along a subsequence of horizons. -/
def CheapPrefixes (b : Nat → Nat) : Prop :=
  ∀ D start : Nat, ∃ n ≥ start, ∃ r, D*r ≤ n ∧ Recurs b r n

theorem incompatible (g : Bool) (x : Nat) (cheap : CheapPrefixes (forcing g x)) :
    ¬ Sustained g x := by
  rintro ⟨k, hk, start, high⟩
  obtain ⟨n, hn, r, hr, recurs⟩ := cheap (36*k) (start + 10*k + 2*x)
  have h := linear_order g x n x r k Nat.lt_two_pow_self hk (high n (by omega)) recurs
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm r k] at h
  rw [Nat.mul_assoc] at hr
  omega

end CollatzHankelGrowth
