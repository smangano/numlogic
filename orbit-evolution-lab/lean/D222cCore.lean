import SmallMachineGrowth
import SmallMachineBound

/-!
# D2.22c · Testing simultaneous bounds at one column

A guard may constrain any subset of a finite list of iterates. The first
part below needs only one-step preservation. The second part generalizes
the prefix identity of SmallMachine1494Prefix.probe_take to any flushing
scanner and any number of columns after the last scanner starts.
-/

namespace D222c
open SmallMachineSlow SmallMachineBound SmallMachineGrowth

/-- At index i, a missing entry imposes no condition. A present entry d
allows d additional binary digits above the common level n. -/
def Holds (c x n : Nat) (a : List (Option Nat)) : Prop :=
  ∀ i d : Nat, a[i]? = some (some d) → run c x i < 2^(n+d)

/-- The finitely many initial observations fit under some common level.
If every step preserves it, observation zero bounds the whole orbit. -/
theorem ceiling {c : Nat} {a : List (Option Nat)} (zero : a[0]? = some (some 0))
    (step : ∀ x n, a.length ≤ n → Holds c x n a → Holds c (tick c x) n a)
    (x : Nat) : ∃ b, ∀ t, run c x t ≤ b := by
  obtain ⟨b, bound⟩ := finite_max (run c x) a.length
  let n := max a.length b
  have initial : Holds c x n a := by
    intro i d hi
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hb : b ≤ n+d := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)
    exact Nat.lt_of_le_of_lt (Nat.le_trans (bound i h) hb) Nat.lt_two_pow_self
  have all (t : Nat) : Holds c (run c x t) n a := by
    induction t with
    | zero => exact initial
    | succ t ih => exact step _ n (Nat.le_max_left _ _) ih
  exact ⟨2^n, fun t => Nat.le_of_lt (all t 0 0 zero)⟩

theorem cycles {c : Nat} {a : List (Option Nat)} (hf : Flushes c)
    (zero : a[0]? = some (some 0))
    (step : ∀ x n, a.length ≤ n → Holds c x n a → Holds c (tick c x) n a) :
    Cycles c :=
  ⟨hf, fun x => repeat_of_bounded (ceiling zero step x)⟩

/-- Start m successive scans and feed the rest of the low n input bits
through the active stack. -/
def cut (c x n m : Nat) : List State :=
  (split c (n-m) (start c x m) (x / 2^m)).1

variable {c : Nat}

private theorem feed_length (w : List State) (b : Nat) :
    (feed c w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [feed, List.length_cons, ih]

private theorem start_length (x n : Nat) : (start c x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [start, List.length_append, feed_length, List.length_singleton, ih]

private theorem feed_take (w : List State) (b i : Nat) :
    (feed c w b).1.take i = (feed c (w.take i) b).1 := by
  induction w generalizing b i with
  | nil => simp [feed]
  | cons q w ih =>
    cases i with
    | zero => rw [List.take_zero, List.take_zero]; rfl
    | succ i => simp only [feed, List.take_succ_cons, ih]

private theorem shift (hf : Flushes c) (w : List State) (x : Nat) :
    stack c (feed c w (x%2)).1 (x/2) = stack c w x / 2 := by
  have e := stack_step hf w x
  have b := feed_bit c w (x%2) (Nat.mod_lt _ (by decide))
  omega

/-- In the growing part of the stack, row i has already advanced m−i
digits by the time row m starts. -/
private theorem starting (hf : Flushes c) (x m i : Nat) (hi : i ≤ m) :
    stack c ((start c x m).take i) (x / 2^m) = run c x i / 2^(m-i) := by
  induction m with
  | zero =>
    rw [show i = 0 by omega, run, List.take_zero, stack]
  | succ m ih =>
    by_cases last : i = m+1
    · subst i
      have e := start_eq hf x 0 (m+1)
      simp only [Nat.mul_zero, Nat.add_zero] at e
      rw [List.take_of_length_le (by rw [start_length]; exact Nat.le_refl _), Nat.sub_self, Nat.pow_zero,
        Nat.div_one, e]
    have le : i ≤ m := by omega
    rw [start, List.take_append_of_le_length (by rw [feed_length, start_length]; exact le),
      feed_take, Nat.pow_succ, ← Nat.div_div_eq_div_mul, shift hf, ih le,
      Nat.div_div_eq_div_mul, show m + 1 - i = m - i + 1 by omega, Nat.pow_succ]

/-- Once the stack has stopped growing, each additional column divides
the residual output of every prefix by two. -/
private theorem advancing (hf : Flushes c) (k : Nat) (w : List State) (x i : Nat) :
    stack c ((split c k w x).1.take i) (x / 2^k) = stack c (w.take i) x / 2^k := by
  induction k generalizing w x with
  | zero => simp [split]
  | succ k ih =>
    rw [split, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ih, feed_take, shift hf,
      Nat.div_div_eq_div_mul]

theorem cut_eq {x n m i : Nat} (hf : Flushes c) (hx : x < 2^n)
    (hi : i ≤ m) (hm : m ≤ n) :
    stack c ((cut c x n m).take i) 0 = run c x i / 2^(n-i) := by
  have h := advancing hf (n-m) (start c x m) (x / 2^m) i
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hm, Nat.div_eq_of_lt hx,
    starting hf x m i hi, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show m - i + (n - m) = n - i by omega] at h
  exact h

theorem cut_iff {x n m i : Nat} (hf : Flushes c) (hx : x < 2^n)
    (hi : i ≤ m) (hm : m ≤ n) (d : Nat) :
    run c x i < 2^(n+d) ↔ stack c ((cut c x n m).take i) 0 < 2^(i+d) := by
  rw [cut_eq hf hx hi hm, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show i + d + (n-i) = n+d by omega]

end D222c

namespace D222c
open SmallMachineSlow SmallMachinePump

/-- After selection only, translate a guard with no gaps or slack. -/
theorem consecutive (c x n m : Nat) :
    Holds c x n (List.replicate m (some 0)) ↔ ∀ i < m, run c x i < 2^n := by
  constructor
  · intro held i hi
    exact held i 0 (by simp [hi])
  · intro all i d entry
    obtain ⟨lt, val⟩ := List.getElem?_eq_some_iff.mp entry
    simp only [List.length_replicate] at lt
    simp at val
    subst d
    exact all i lt

end D222c
