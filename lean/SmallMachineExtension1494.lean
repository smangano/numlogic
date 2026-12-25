import SmallMachineGrowth

/-!
# Full-integer extension tests for table 1494

A test appends j high bits to the initial row and reads the *whole*
integer at tick n+j. Width n allows leading zeros. The all-width
three-bit conclusion below is conditional on a restriction on two-bit
ties. The lower bound of three bits has no hypothesis.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

/-- Agreement on every initial extension of length at most k. -/
def Agree (n x z k : Nat) : Prop :=
  ∀ j, j ≤ k → ∀ t, t < 2^j →
    run 1494 (x + 2^n*t) (n+j) = run 1494 (z + 2^n*t) (n+j)

def Sufficient (k : Nat) : Prop :=
  ∀ n x z, x < 2^n → z < 2^n → Agree n x z k → ∀ d, Agree n x z d

/-- The full-integer answers through two bits do not suffice.
Both inputs fit the same padded width, 16. -/
theorem two_tied : Agree 16 19450 56826 2 := by
  have answers : ∀ j : Fin 3, ∀ t : Fin (2^j.val),
      run 1494 (19450 + 2^16*t.val) (16+j.val) =
      run 1494 (56826 + 2^16*t.val) (16+j.val) := by decide +kernel
  exact fun j hj t ht => answers ⟨j, by omega⟩ ⟨t, ht⟩

theorem three_split :
    run 1494 (19450 + 2^16*5) 19 = 15354 ∧
    run 1494 (56826 + 2^16*5) 19 = 11743 := by decide +kernel

theorem two_insufficient : ¬ Sufficient 2 := by
  intro h
  have eq := h 16 19450 56826 (by decide) (by decide) two_tied 3 3 (by decide) 5 (by decide)
  exact absurd (three_split.1.symm.trans (eq.trans three_split.2)) (by decide)

private theorem fits {n x : Nat} (hx : x < 2^n) (b : Bit) :
    x + 2^n*b.val < 2^(n+1) := by
  rw [Nat.pow_succ]
  rcases (by decide : ∀ b : Bit, b.val = 0 ∨ b.val = 1) b with h|h <;>
    rw [h] <;> omega

private theorem child_test (n x j t : Nat) (b : Bit) :
    run 1494 (x + 2^n*b.val + 2^(n+1)*t) (n+1+j) =
    run 1494 (x + 2^n*(b.val+2*t)) (n+(j+1)) := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add (2^n) b.val, Nat.add_assoc,
    Nat.add_assoc n, Nat.add_comm 1 j]

/-- The two high-bit choices at one width lead to tests at the next width. -/
theorem Agree.child {n x z k : Nat} (h : Agree n x z (k+1)) (b : Bit) :
    Agree (n+1) (x + 2^n*b.val) (z + 2^n*b.val) k := by
  intro j hj t ht
  rw [child_test, child_test]
  exact h (j+1) (by omega) _ (by rw [Nat.pow_succ]; omega)

/-- A local criterion for the full-integer question at arbitrary depth.
Its premise still ranges over every starting width. -/
theorem sufficient_iff (k : Nat) :
    Sufficient k ↔
    ∀ n x z, x < 2^n → z < 2^n → Agree n x z k → Agree n x z (k+1) := by
  refine ⟨fun h n x z hx hz he => h n x z hx hz he _, ?_⟩
  intro step n x z hx hz he d
  induction d generalizing n x z with
  | zero => exact fun j hj => he j (by omega)
  | succ d ih =>
    intro j hj t ht
    cases j with
    | zero => exact he 0 (by omega) t ht
    | succ j =>
      let b := low t
      have bit : b.val + 2*(t/2) = t := Nat.mod_add_div t 2
      rw [Nat.pow_succ] at ht
      have e := ih _ _ _ (fits hx b) (fits hz b) ((step n x z hx hz he).child b)
        j (by omega) (t/2) (by omega)
      rwa [child_test, child_test, bit] at e

/-- The next column, including the new scan that starts at this bit. -/
def extend (w : List State) (b : Bit) : List State :=
  let r := feed 1494 w b.val
  r.1 ++ [next 1494 0 (low r.2)]

private theorem extend_cons (q : State) (w : List State) (b : Bit) :
    extend (q :: w) b =
      next 1494 q b :: extend w (low (out 1494 q b)) := by
  have e : low b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  simp only [extend, feed, e, List.cons_append]
  rw [show (low (out 1494 q b)).val = out 1494 q b from
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem start_mod (x n : Nat) :
    start 1494 (x % 2^n) n = start 1494 x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : start 1494 (x % 2^(n+1)) n = start 1494 x n := by
      rw [← ih (x % 2^(n+1)), Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), ih]
    rw [start, h, start, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem start_child {x n : Nat} (hx : x < 2^n) (b : Bit) :
    start 1494 (x + 2^n*b.val) (n+1) = extend (start 1494 x n) b := by
  have e : start 1494 (x + 2^n*b.val) n = start 1494 x n := by
    rw [← start_mod (x + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  rw [start, e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx,
    Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
  rfl

/-- In time order A = 0, B = 1, C = 2. The two words may agree. At
their first difference, one must start with AC and the other with C.
The experiments gave CB on the latter side, but we do not need B. -/
def Shape : List State → List State → Prop
  | [], [] => True
  | a :: u, b :: v =>
    if a = b then Shape u v else
      (a = 2 ∧ b = 0 ∧ v.head? = some 2) ∨
      (a = 0 ∧ b = 2 ∧ u.head? = some 2)
  | _, _ => False

private theorem not_C (u : List State) (b : Bit) (hb : b = 1) :
    (extend u b).head? ≠ some 2 := by
  subst b
  cases u with
  | nil => decide +kernel
  | cons q qs =>
    rw [extend_cons, List.head?_cons]
    exact (by decide +kernel : ∀ q : State, some (next 1494 q 1) ≠ some 2) q

/-- If one letter is A, input 1 makes B face A. For B versus C, input 0
makes C face A, but the A side passes on 1 and cannot next produce C. -/
private theorem expose (p q : State) (ne : p ≠ q) (u v : List State) :
    ∃ b : Bit, ¬ Shape (extend (p :: u) b) (extend (q :: v) b) := by
  have table : ∀ p q : State, p ≠ q → ∃ b : Bit,
      next 1494 p b ≠ next 1494 q b ∧
      (next 1494 p b = 2 → next 1494 q b = 0 → low (out 1494 q b) = 1) ∧
      (next 1494 p b = 0 → next 1494 q b = 2 → low (out 1494 p b) = 1) := by
    decide +kernel
  obtain ⟨b, diff, left, right⟩ := table p q ne
  refine ⟨b, ?_⟩
  rw [extend_cons, extend_cons, Shape, if_neg diff]
  rintro (⟨h₁,h₂,h⟩ | ⟨h₁,h₂,h⟩)
  · exact not_C v _ (left h₁ h₂) h
  · exact not_C u _ (right h₁ h₂) h

/-- A common prefix permutes the two input bits. Thus neither choice
needed by 'expose' can be lost on the way to the first difference. -/
theorem recover {u v : List State} (len : u.length = v.length)
    (both : ∀ b, Shape (extend u b) (extend v b)) : u = v := by
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons p u ih =>
    cases v with
    | nil => simp at len
    | cons q v =>
      by_cases eq : p = q
      · subst q
        have perm : ∀ a : State, ∀ i : Bit, ∃ b : Bit, low (out 1494 a b) = i := by
          decide +kernel
        refine congrArg (List.cons p) (ih (Nat.succ.inj len) ?_)
        intro i
        obtain ⟨b, hb⟩ := perm p i
        have e := both b
        rwa [extend_cons, extend_cons, Shape, if_pos rfl, hb] at e
      · obtain ⟨b, no⟩ := expose p q eq u v
        exact (no (both b)).elim

private theorem start_length (x n : Nat) : (start 1494 x n).length = n := by
  have len : ∀ w : List State, ∀ b, (feed 1494 w b).1.length = w.length := by
    intro w
    induction w with
    | nil => exact fun _ => rfl
    | cons q qs ih => intro b; simp only [feed, List.length_cons, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp only [start, List.length_append, len, ih, List.length_singleton]

/-- This is the remaining, unproved hypothesis at a single width. -/
def TwoBitShape (n : Nat) : Prop :=
  ∀ x z, x < 2^n → z < 2^n → Agree n x z 2 →
    Shape (start 1494 x n) (start 1494 z n)

/-- Only the shapes at the *next* width are needed. -/
theorem equal_columns {n x z : Nat} (shape : TwoBitShape (n+1))
    (hx : x < 2^n) (hz : z < 2^n) (agree : Agree n x z 3) :
    start 1494 x n = start 1494 z n := by
  apply recover (by rw [start_length, start_length])
  intro b
  have e := shape _ _ (fits hx b) (fits hz b) (agree.child b)
  rwa [start_child hx, start_child hz] at e

/-- The column identity works at any time after the cut, independent
of the length of the appended high word. -/
theorem future {n x z : Nat} (hx : x < 2^n) (hz : z < 2^n)
    (same : start 1494 x n = start 1494 z n) (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) := by
  have hf : Flushes 1494 := by decide +kernel
  rw [run_add, run_add, start_eq hf, start_eq hf, Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hz, same]

theorem three_future {n x z : Nat} (shape : TwoBitShape (n+1))
    (hx : x < 2^n) (hz : z < 2^n) (agree : Agree n x z 3) (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) :=
  future hx hz (equal_columns shape hx hz agree) y t

theorem three_sufficient (shape : ∀ n, TwoBitShape n) : Sufficient 3 :=
  fun n _ _ hx hz agree _ j _ t _ => three_future (shape (n+1)) hx hz agree t j

end SmallMachine1494.Extensions
