import CollatzWidthGrowth

/-!
# Embedding a computation in sparse Collatz residue classes

The simulation lives on the odd class 1 modulo 2^(5*m). Every two
steps there perform one step of an arbitrary map on natural numbers.
Only low residues lacking a finite descent certificate can be changed.
If the simulated map has a finite affine table, so does the result.

No computability or proof-theoretic assumption is needed for this reduction.
-/

namespace CollatzSparseMachine

open CollatzDescent CollatzRunDescent CollatzWidthGrowth CollatzDigitEnvelope

def size (m : Nat) := 2^(5*m)

def safe (a w : Nat) : Bool :=
  (List.range (w+1)).any (fun t => decide (iterate a t < a))

theorem safe_iff (a w : Nat) : safe a w = true ↔ ∃ t ≤ w, iterate a t < a := by
  simp [safe, List.any_eq_true, Nat.lt_succ_iff]

def code (m q : Nat) := 1 + size m * q

/-- The exceptional classes other than 1 enter the simulated machine
after one forced halving. The first branch is unchanged on all evens. -/
def wrap (m : Nat) (g : Nat → Nat) (n : Nat) : Nat :=
  let a := n % size m
  let q := n / size m
  if n % 2 = 0 then step n
  else if a = 1 then 2 * code m (g q)
  else if safe a (5*m) then step n
  else 2 * code m q

def run (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => run f (f x) t

def Hits (f : Nat → Nat) (x target : Nat) : Prop := ∃ t, run f x t = target

def Total (f : Nat → Nat) : Prop := ∀ x, 0 < x → Hits f x 1

private theorem size_bounds (m : Nat) (hm : 0 < m) :
    1 < size m ∧ size m % 2 = 0 := by
  unfold size
  exact ⟨Nat.one_lt_two_pow (by omega), Nat.two_pow_mod_two_eq_zero.mpr (by omega)⟩

theorem even_exact (m : Nat) (g : Nat → Nat) (n : Nat) :
    wrap m g (2*n) = n := by simp [wrap]

private theorem code_step (m : Nat) (g : Nat → Nat) (q : Nat) (hm : 0 < m) :
    wrap m g (code m q) = 2 * code m (g q) := by
  obtain ⟨big, even⟩ := size_bounds m hm
  have odd : code m q % 2 = 1 := by
    unfold code
    rw [Nat.add_mod, Nat.mul_mod, even]
    simp
  unfold wrap code
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt big,
    Nat.add_mul_div_left _ _ (by omega : 0 < size m), Nat.div_eq_of_lt big]
  unfold code at odd
  simp [odd]

/-- With 0 absorbing in the source, the usual 1,2 cycle is intact. -/
theorem one_two (m : Nat) (g : Nat → Nat) (hm : 0 < m) (fixed : g 0 = 0) :
    wrap m g 1 = 2 ∧ wrap m g 2 = 1 := by
  exact ⟨by simpa [fixed, code] using code_step m g 0 hm, even_exact m g 1⟩

theorem simulate (m : Nat) (g : Nat → Nat) (q t : Nat) (hm : 0 < m) :
    run (wrap m g) (code m q) (2*t) = code m (run g q t) ∧
    run (wrap m g) (code m q) (2*t+1) = 2 * code m (run g q (t+1)) := by
  induction t generalizing q with
  | zero => simp [run, code_step m g q hm]
  | succ t ih =>
    rw [Nat.mul_succ, show 2*t+2+1 = 2*t+1+2 by omega]
    have pair (u : Nat) : run (wrap m g) (code m q) (u+2) =
        run (wrap m g) (code m (g q)) u := by
      rw [run, run, code_step m g q hm, even_exact]
    rw [pair, pair]
    exact ih (g q)

theorem code_hits_iff (m : Nat) (g : Nat → Nat) (q : Nat) (hm : 0 < m) :
    Hits (wrap m g) (code m q) 1 ↔ Hits g q 0 := by
  constructor
  · rintro ⟨t, hit⟩
    obtain ⟨even, odd⟩ := simulate m g q (t/2) hm
    rcases show t = 2*(t/2) ∨ t = 2*(t/2)+1 by omega with eq | eq
    · rw [eq, even] at hit
      refine ⟨t/2, ?_⟩
      have pos := (size_bounds m hm).1
      unfold code at hit
      by_cases zero : run g q (t/2) = 0
      · exact zero
      · have := Nat.mul_pos (show 0 < size m by omega) (Nat.pos_of_ne_zero zero)
        omega
    · rw [eq, odd] at hit
      omega
  · rintro ⟨t, hit⟩
    exact ⟨2*t, by rw [(simulate m g q t hm).1, hit]; simp [code]⟩

theorem run_add (f : Nat → Nat) (x t u : Nat) :
    run f x (t+u) = run f (run f x t) u := by
  induction t generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih => rw [Nat.succ_add]; exact ih _

def Enters (m : Nat) (g : Nat → Nat) (n : Nat) : Prop :=
  ∃ t q, run (wrap m g) n t = code m q

private theorem back {m : Nat} {g : Nat → Nat} {n : Nat}
    (h : Enters m g (wrap m g n)) : Enters m g n := by
  obtain ⟨t, q, hit⟩ := h
  exact ⟨t+1, q, hit⟩

private theorem transfer (m : Nat) (g : Nat → Nat)
    (h : ∀ n, Enters m g n ∨ wrap m g n = step n)
    (x t : Nat) (hit : Enters m g (iterate x t)) : Enters m g x := by
  induction t generalizing x with
  | zero => exact hit
  | succ t ih =>
    rcases h x with done | normal
    · exact done
    · apply back
      rw [normal]
      exact ih (step x) hit

private theorem safe_lift (n w : Nat) (h : safe (n % 2^w) w) :
    ∃ t, iterate n t < n := by
  obtain ⟨t, early, desc⟩ := (safe_iff _ _).mp h
  have split : n = n%2^w + 2^t*(2^(w-t)*(n/2^w)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le early]
    exact (Nat.mod_add_div n (2^w)).symm
  have lift := contraction_lifts (n%2^w) t 1 (by simpa using desc) (2^(w-t)*(n/2^w))
  rw [← split, Nat.one_mul] at lift
  exact ⟨t, lift⟩

/-- Every positive input eventually enters the code class, independently
of the behavior of the simulated program. -/
theorem enters_code (m : Nat) (g : Nat → Nat) (x : Nat) (hx : 0 < x) :
    Enters m g x := by
  have simulation (q : Nat) : Enters m g (2 * code m q) :=
    ⟨1, q, even_exact m g _⟩
  have either (x : Nat) : Enters m g x ∨
      (wrap m g x = step x ∧ (x%2 = 0 ∨ safe (x % size m) (5*m))) := by
    by_cases even : x%2 = 0
    · exact Or.inr ⟨by simp [wrap, even], Or.inl even⟩
    by_cases tagged : x % size m = 1
    · left
      apply back
      simpa [wrap, even, tagged] using simulation (g (x / size m))
    by_cases cert : safe (x % size m) (5*m)
    · exact Or.inr ⟨by simp [wrap, even, tagged, cert], Or.inr cert⟩
    · left
      apply back
      simpa [wrap, even, tagged, cert] using simulation (x / size m)
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases either x with done | ⟨_, cases⟩
    · exact done
    have drop : ∃ t, iterate x t < x := by
      rcases cases with even | cert
      · exact ⟨1, by change step x < x; rw [step, if_pos even]; omega⟩
      · exact safe_lift x (5*m) cert
    obtain ⟨t, smaller⟩ := drop
    have pos : 0 < iterate x t := by
      have bound := scaled_input_le_iterate x t
      have strict := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hx) bound
      exact Nat.pos_of_ne_zero (fun zero => by rw [zero, Nat.mul_zero] at strict; omega)
    exact transfer m g (fun n => (either n).imp_right And.left) x t (ih _ smaller pos)


theorem total_iff (m : Nat) (g : Nat → Nat) (hm : 0 < m) :
    Total (wrap m g) ↔ ∀ q, Hits g q 0 := by
  constructor
  · intro all q
    exact (code_hits_iff m g q hm).mp (all _ (by unfold code; omega))
  · intro all x hx
    obtain ⟨t, q, hit⟩ := enters_code m g x hx
    obtain ⟨u, done⟩ := (code_hits_iff m g q hm).mpr (all q)
    exact ⟨t+u, by rw [run_add, hit, done]⟩

def Repeats (f : Nat → Nat) (x : Nat) : Prop :=
  ∃ i j, i < j ∧ run f x i = run f x j

/-- A source whose every orbit repeats gives a wrapper whose every
positive orbit repeats, without first proving that any orbit hits 1. -/
theorem repeats_of_source (m : Nat) (g : Nat → Nat) (hm : 0 < m)
    (repeats : ∀ q, Repeats g q) (x : Nat) (hx : 0 < x) :
    Repeats (wrap m g) x := by
  obtain ⟨t, q, hit⟩ := enters_code m g x hx
  obtain ⟨i, j, lt, eq⟩ := repeats q
  refine ⟨t+2*i, t+2*j, by omega, ?_⟩
  rw [run_add, run_add (wrap m g) x t (2*j), hit, (simulate m g q i hm).1,
    (simulate m g q j hm).1, eq]

/-- Once repetition is settled, excluding cycles disjoint from 1 is
exactly the remaining termination question. -/
theorem cycles_iff (f : Nat → Nat) (pos : ∀ x, 0 < x → 0 < f x)
    (rep : ∀ x, 0 < x → Repeats f x) :
    (∀ y p, 0 < y → 0 < p → run f y p = y → Hits f y 1) ↔ Total f := by
  constructor
  · intro cycles x hx
    obtain ⟨i, j, lt, eq⟩ := rep x hx
    have high (n k : Nat) (hn : 0 < n) : 0 < run f n k := by
      induction k generalizing n with
      | zero => exact hn
      | succ k ih => exact ih _ (pos _ hn)
    have lap : run f (run f x i) (j-i) = run f x i := by
      rw [← run_add, Nat.add_sub_of_le (by omega), eq]
    obtain ⟨t, hit⟩ := cycles _ _ (high x i hx) (by omega) lap
    exact ⟨i+t, by rw [run_add, hit]⟩
  · exact fun all y _ hy _ _ => all y hy

theorem wrap_pos (m : Nat) (g : Nat → Nat) (n : Nat) (pos : 0 < n) :
    0 < wrap m g n := by
  have high : 0 < step n := by unfold step; split <;> omega
  simp only [wrap, code]
  repeat first | exact high | omega | split

/-- A finite residue table with affine dependence on the high quotient.
This includes constant rows. -/
def Table (g : Nat → Nat) (d : Nat) : Prop :=
  0 < d ∧ ∀ a < d, ∃ b c : Nat, ∀ q, g (a+d*q) = b+c*q

private theorem parts (m a d q : Nat) :
    (a+size m*d*q) % size m = a % size m ∧
    (a+size m*d*q) / size m = a / size m + d*q := by
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (show 0 < size m from Nat.two_pow_pos _)]
  exact ⟨rfl, rfl⟩

theorem table_wrap (m : Nat) (g : Nat → Nat) (hm : 0 < m) (d : Nat) (table : Table g d) :
    Table (wrap m g) (size m*d) := by
  have pos : 0 < size m := Nat.two_pow_pos _
  have even := (size_bounds m hm).2
  refine ⟨Nat.mul_pos pos table.1, ?_⟩
  intro a ha
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero even
  have parity (q : Nat) : (a+size m*d*q) % 2 = a%2 := by
    rw [hk, Nat.mul_assoc, Nat.mul_assoc 2, Nat.add_mul_mod_self_left]
  have orig (q : Nat) : step (a+size m*d*q) = step a + stepScale a * (k*d)*q := by
    rw [hk, Nat.mul_assoc 2, Nat.mul_assoc 2, step_add_two_mul, Nat.mul_assoc (stepScale a)]
  by_cases ev : a%2 = 0
  · exact ⟨step a, stepScale a * (k*d), fun q => by simp only [wrap, parity, ev, if_true, orig]⟩
  by_cases tagged : a % size m = 1
  · obtain ⟨b,c,row⟩ := table.2 (a / size m)
      ((Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm d]))
    refine ⟨2 * code m b, 2 * (size m * c), fun q => ?_⟩
    simp only [wrap, parity, ev, if_false, (parts m a d q).1, (parts m a d q).2,
      tagged, if_true, row]
    simp only [code, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  by_cases cert : safe (a % size m) (5*m)
  · refine ⟨step a, stepScale a * (k*d), fun q => ?_⟩
    simp only [wrap, parity, ev, if_false, (parts m a d q).1, tagged, cert, if_true, orig]
  · refine ⟨2 * code m (a / size m), 2 * (size m * d), fun q => ?_⟩
    simp only [wrap, parity, ev, if_false, (parts m a d q).1, (parts m a d q).2,
      tagged, cert, Bool.false_eq_true]
    simp only [code, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- A full residue class, including all of its higher-bit lifts, keeps
the exact Collatz rule when its low representative descends in time. -/
theorem agrees (m : Nat) (g : Nat → Nat) (n : Nat)
    (cert : safe (n % size m) (5*m)) : wrap m g n = step n := by
  have ne : n % size m ≠ 1 := by
    intro eq
    rw [eq, safe_iff] at cert
    obtain ⟨t, _, lt⟩ := cert
    have lower := scaled_input_le_iterate 1 t
    have zero : iterate 1 t = 0 := by omega
    rw [zero, Nat.mul_zero, Nat.mul_one] at lower
    have : 0 < 3^oddCount 1 t := Nat.pow_pos (by decide)
    omega
  simp [wrap, ne, cert]

/-- All potentially altered rows of the wrapper, regardless of the
program or the higher quotient. -/
def exceptions (m : Nat) : List Nat :=
  (List.range (size m)).filter (fun a => !safe a (5*m))

theorem changed_row (m : Nat) (g : Nat → Nat) (n : Nat)
    (changed : wrap m g n ≠ step n) : n % size m ∈ exceptions m := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
    by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (fun yes => changed (agrees _ _ _ yes))⟩

private theorem majorize (xs : List Nat) (p q : Nat → Bool)
    (inc : ∀ n ∈ xs, p n → q n) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun n hn => inc n (List.mem_cons_of_mem _ hn))
    by_cases yes : p a
    · have h := inc a List.mem_cons_self yes
      simpa [List.filter_cons, yes, h] using tail
    · rw [List.filter_cons, if_neg yes, List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- A uniform count usable for other machines with the same descent
certificates. The first 27^m inputs are allowed to be arbitrary. -/
theorem count_bound (m : Nat) (p : Nat → Bool)
    (kept : ∀ a < size m, 27^m ≤ a → iterate a (5*m) < a → p a = false) :
    ((List.range (size m)).filter p).length ≤ 27^m + 29^m := by
  let k := 27^m
  let h := fun a => decide (3*m < oddCount a (5*m))
  have le : k ≤ size m := by
    unfold size
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let tail := (List.range (size m-k)).map (fun i => k+i)
  have split : List.range (size m) = List.range k ++ tail := by
    simpa only [Nat.add_sub_of_le le] using (List.range_add (n := k) (m := size m-k))
  have high : ((List.range (size m)).filter h).length ≤ 29^m := high_odd_count_bound m
  have tailLe : (tail.filter p).length ≤ (tail.filter h).length := by
    apply majorize
    intro a member yes
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp member
    have := List.mem_range.mp hi
    have fits : a < size m := by omega
    have large : 27^m ≤ a := by change k ≤ a; omega
    apply decide_eq_true
    apply Nat.lt_of_not_ge
    intro few
    have small : 3^oddCount a (5*m) ≤ 27^m := by
      rw [show 27 = 3^3 by decide, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) few
    have env := digit_envelope a (5*m) fits
    have := kept a fits large (by omega)
    simp [yes] at this
  have first := List.length_filter_le p (List.range k)
  rw [List.length_range] at first
  rw [split, List.filter_append, List.length_append] at high ⊢
  change _ ≤ k + 29^m
  omega

theorem exceptions_bound (m : Nat) :
    (exceptions m).length ≤ 27^m + 29^m := by
  apply count_bound
  intro a _ _ desc
  have cert := (safe_iff a (5*m)).mpr ⟨_, Nat.le_refl _, desc⟩
  simp [cert]

/-- For any desired integer factor K there is a fixed finite modulus
whose potentially changed fraction is strictly less than 1/K for K>0. -/
theorem arbitrarily_close (K : Nat) :
    ∃ m, 0 < m ∧ K * (exceptions m).length < size m := by
  obtain ⟨m, le⟩ := larger_power_overtakes 29 32 (2*K+1) (by decide) (by decide)
  have pos : 0 < m := by
    cases m with
    | zero => simp at le
    | succ => omega
  refine ⟨m, pos, ?_⟩
  have few : (exceptions m).length ≤ 2 * 29^m := by
    have := exceptions_bound m
    have := Nat.pow_le_pow_left (by decide : 27 ≤ 29) m
    omega
  calc
    _ ≤ K * (2 * 29^m) := Nat.mul_le_mul_left _ few
    _ = 2*K * 29^m := by ac_rfl
    _ ≤ (2*K+1) * 29^m := Nat.mul_le_mul_right _ (by omega)
    _ < 32^m := le
    _ = _ := by unfold size; rw [Nat.pow_mul]

end CollatzSparseMachine
