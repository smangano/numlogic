import CollatzHankelGrowth

/-!
# Recurrence order after an orbit repeats

A repeat at clocks i < j gives a rational recurrence of order j for the
entire weighted sequence. For orbits entering the cycle 1,2 the bound
is sharp on every sufficiently long prefix.
-/

namespace CollatzRepeatOrder

open CollatzDescent CollatzDyadicGuard CollatzTwoUnit CollatzTernaryHistory
  CollatzHankelBox CollatzHankelGrowth

private theorem next (g : Bool) (x i : Nat) :
    state g x (i+1) = machine g (state g x i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (machine g x)

/-- Coefficients for a single column in an order-j relation. -/
private def single (a : Int) : Nat → Nat → List Int
  | 0, j => a :: List.replicate (j-1) 0
  | i+1, j => 0 :: single a i (j-1)

private theorem single_spec (a : Int) (i j : Nat) (lt : i < j) (f : Nat → Nat) :
    (single a i j).length = j ∧ dot (single a i j) f = a * (f i : Int) := by
  induction i generalizing j f with
  | zero =>
    have zero (k : Nat) (u : Nat → Nat) : dot (List.replicate k 0) u = 0 := by
      induction k generalizing u with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, dot, ih]
    simp [single, dot, zero]
    omega
  | succ i ih =>
    obtain ⟨len, eq⟩ := ih (j-1) (by omega) (fun k => f (k+1))
    simp only [single, List.length_cons, len, dot, Int.zero_mul, Int.zero_add, eq]
    exact ⟨by omega, True.intro⟩

theorem scaled_repeat (g : Bool) (x i j : Nat) (eq : state g x i = state g x j)
    (k : Nat) :
    scale g x i * forcing g x (k+j) = scale g x j * forcing g x (k+i) := by
  have loop (t : Nat) : state g x (t+i) = state g x (t+j) ∧
      scale g x i * scale g x (t+j) = scale g x j * scale g x (t+i) := by
    induction t with
    | zero => simp [eq, Nat.mul_comm]
    | succ t ih =>
      rw [Nat.succ_add, Nat.succ_add, next, next, scale, scale, ih.1,
        Nat.mul_left_comm (scale g x i), Nat.mul_left_comm (scale g x j), ih.2]
      exact ⟨rfl,rfl⟩
  unfold forcing
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, (loop k).1, (loop k).2]

/-- A single coefficient list works simultaneously for every horizon. -/
theorem repeat_order (g : Bool) (x i j : Nat) (lt : i < j)
    (eq : state g x i = state g x j) (n : Nat) : Recurs (forcing g x) j n := by
  refine ⟨scale g x i, single (scale g x j) i j,
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (scale_pos _ _ _)),
    (single_spec _ _ _ lt id).1, fun k _ => ?_⟩
  rw [(single_spec _ _ _ lt _).2, ← Int.natCast_mul, ← Int.natCast_mul, scaled_repeat g x i j eq]

private theorem dot_twelve (p : List Int) (f h : Nat → Nat)
    (eq : ∀ j < p.length, h j = 12 * f j) :
    dot p h = 12 * dot p f := by
  induction p generalizing f h with
  | nil => simp [dot]
  | cons c cs ih =>
    rw [List.length_cons] at eq
    rw [dot, dot, eq 0 (by omega), Int.natCast_mul, show ((12 : Nat) : Int) = 12 by rfl,
      Int.mul_left_comm c 12, Int.mul_add, ih (fun j => f (j+1)) _ (fun j hj => eq _ (by omega))]

private theorem zero_first (b : Nat → Nat) (t : Nat)
    (period : ∀ k ≥ t+1, b (k+2) = 12 * b k)
    (defect : b (t+2) ≠ 12 * b t) (q c : Int) (cs : List Int)
    (here : q * (b (t + (cs.length+1)) : Int) =
      dot (c :: cs) (fun j => b (t+j)))
    (later : q * (b (t+2 + (cs.length+1)) : Int) =
      dot (c :: cs) (fun j => b (t+2+j))) : c = 0 := by
  rw [dot] at here later
  have tail (j : Nat) (_ : j < cs.length) :
      b (t+2+(j+1)) = 12 * b (t+(j+1)) := by
    rw [Nat.add_right_comm t 2]
    exact period _ (by omega)
  rw [Nat.add_right_comm t 2 (cs.length+1), period _ (by omega),
      Int.natCast_mul, show ((12 : Nat) : Int) = 12 by rfl, Int.mul_left_comm q,
      here, dot_twelve cs (fun j => b (t+(j+1))) _ tail, Int.mul_add,
      Int.mul_left_comm 12 c] at later
  have mul : c * (12 * (b t : Int) - b (t+2)) = 0 := by
    rw [Int.mul_sub]
    simp only [Nat.add_zero] at later
    omega
  apply (Int.mul_eq_zero.mp mul).resolve_right
  intro bad
  apply defect
  omega

/-- A geometrically periodic tail with a genuine last discrepancy has no
shorter recurrence after 2t+3 terms. The final mismatch peels off one
initial coefficient at a time. -/
theorem tail_lower (b : Nat → Nat) (t r n : Nat)
    (phase : (b t = 0 ∧ b (t+1) ≠ 0) ∨ (b t ≠ 0 ∧ b (t+1) = 0))
    (period : ∀ k ≥ t, b (k+2) = 12 * b k)
    (defect : ∀ i, i+1 = t → b (i+2) ≠ 12 * b i)
    (long : 2*t+3 ≤ n) (recurs : Recurs b r n) : t+2 ≤ r := by
  obtain ⟨q,cs,ne,len,step⟩ := recurs
  subst r
  induction cs generalizing b t n with
  | nil =>
    have first := step t (by simp; omega)
    have second := step (t+1) (by simp; omega)
    rw [dot] at first second
    have f := (Int.mul_eq_zero.mp first).resolve_left ne
    have s := (Int.mul_eq_zero.mp second).resolve_left ne
    simp only [List.length_nil, Nat.add_zero, Int.natCast_eq_zero] at f s
    omega
  | cons c cs ih =>
    rw [List.length_cons] at step ⊢
    by_cases done : t+2 ≤ cs.length+1
    · exact done
    cases t with
    | zero =>
      have empty : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst cs
      have h := step 0 (by simp; omega)
      have k := step 1 (by simp; omega)
      simp only [List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_zero,
        dot, Int.add_zero] at h k phase
      rcases phase with ⟨z,nz⟩ | ⟨nz,z⟩
      · rw [z, Int.natCast_zero, Int.mul_zero] at h
        exact False.elim (nz (Int.natCast_eq_zero.mp ((Int.mul_eq_zero.mp h).resolve_left ne)))
      · rw [z, Int.natCast_zero, Int.mul_zero] at k
        have v := Int.natCast_eq_zero.mp ((Int.mul_eq_zero.mp k).resolve_left ne)
        have := period 0 (by omega)
        change b 2 = 12 * b 0 at this
        omega
    | succ t =>
      have h := zero_first b t period (defect t rfl) q c cs
        (step t (by omega)) (step (t+2) (by omega))
      subst c
      have lower := ih (fun j => b (j+1)) t (n-1) phase
        (fun k hk => by
          change b (k+2+1) = _
          rw [Nat.add_right_comm]
          exact period _ (by omega))
        (fun i hi => by
          change b (i+2+1) ≠ _
          rw [Nat.add_right_comm]
          exact defect _ (by omega))
        (by omega) (by
          intro i hi
          have row := step i (by omega)
          rw [dot, Int.zero_mul, Int.zero_add] at row
          exact row)
      omega

def InCycle (y : Nat) : Prop := y = 1 ∨ y = 2

def FirstEntry (g : Bool) (x t : Nat) : Prop :=
  InCycle (state g x t) ∧ ∀ k < t, ¬ InCycle (state g x k)

private theorem in_cycle (g : Bool) (x t : Nat) (ent : InCycle (state g x t)) :
    InCycle (state g x (t+1)) ∧ state g x (t+2) = state g x t ∧
    factor (state g x (t+1)) * factor (state g x t) = 12 := by
  rw [next g x (t+1), next g x t]
  rcases ent with h | h <;> rw [h] <;> cases g <;> simp [InCycle, factor, machine, neighbor, step]

private theorem cycle_period (g : Bool) (x t : Nat) (ent : InCycle (state g x t)) :
    ∀ k ≥ t, forcing g x (k+2) = 12 * forcing g x k := by
  intro k hk
  have mem : InCycle (state g x k) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => exact ent
    | succ d ih => exact (in_cycle g x _ ih).1
  obtain ⟨_,loop,weight⟩ := in_cycle g x k mem
  unfold forcing
  rw [loop, scale, scale, ← Nat.mul_assoc, weight, Nat.mul_assoc]

private theorem forcing_zero (g : Bool) (x t : Nat) :
    forcing g x t = 0 ↔ state g x t % 2 = 0 := by
  unfold forcing
  rw [Nat.mul_eq_zero, or_iff_right (Nat.ne_of_gt (scale_pos _ _ _))]
  unfold digit
  split <;> try split
  all_goals omega

private theorem predecessor (g : Bool) (y : Nat) (off : ¬InCycle y)
    (onto : InCycle (machine g y)) : y = 4 ∧ machine g y = 2 := by
  unfold InCycle at off onto
  cases g <;> simp [machine, neighbor, step] at onto ⊢ <;>
    (repeat' first | omega | split at *)

private theorem cycle_defect (g : Bool) (x t : Nat) (ent : FirstEntry g x t) :
    ∀ i, i+1 = t → forcing g x (i+2) ≠ 12 * forcing g x i := by
  intro i eq
  subst t
  obtain ⟨mem,first⟩ := ent
  rw [next] at mem
  obtain ⟨prev,now⟩ := predecessor g _ (first i (by omega)) mem
  have zero := (forcing_zero g x i).mpr (by rw [prev])
  rw [zero, Nat.mul_zero, ne_eq, forcing_zero, next, next, now]
  cases g <;> decide

/-- If t is the first clock at 1 or 2, every prefix of length at least
2t+3 has least recurrence order exactly t+2. The upper bound holds at
all lengths. -/
theorem entry_exact (g : Bool) (x t n : Nat) (ent : FirstEntry g x t)
    (long : 2*t+3 ≤ n) :
    Recurs (forcing g x) (t+2) n ∧ ∀ r, Recurs (forcing g x) r n → t+2 ≤ r := by
  have mem := ent.1
  refine ⟨repeat_order g x t (t+2) (by omega) (in_cycle g x _ mem).2.1.symm n, ?_⟩
  intro r recurs
  apply tail_lower _ t r n _ (cycle_period g x t mem) (cycle_defect g x t ent) long recurs
  simp only [ne_eq, forcing_zero]
  rw [next]
  rcases mem with h | h <;> rw [h] <;> cases g <;> decide

end CollatzRepeatOrder
