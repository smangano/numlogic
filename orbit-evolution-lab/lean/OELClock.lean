import SmallMachineSlow

/-!
# Replay a finite-state clock found by OEL

A reader labels the canonical low-first expansion of a natural number.
The empty word represents zero. Each scanner step drops its first emission,
so comparisons of input and output bits lag the input by one wire.
-/

namespace OELClock
open SmallMachineSlow

structure Reader where
  dest : List Nat
  labels : List Nat

def advance (s : Reader) (a b : Nat) := s.dest.getD (2*a+b) 0

def read (s : Reader) (a x : Nat) : Nat :=
  if x = 0 then a else read s (advance s a (x%2)) (x/2)
termination_by x
decreasing_by omega

theorem read_step (s : Reader) (a x : Nat) (hx : 0 < x) :
    read s a x = read s (advance s a (x%2)) (x/2) := by
  rw [read, if_neg (Nat.ne_of_gt hx)]

def label (s : Reader) (x : Nat) := s.labels.getD (read s 0 x) 0

/-- After a nonempty input prefix, q is the scanner state, a the input
reader, t the reader on all retained emissions, and r its state at the
most recent 1 (or the start state). prev awaits comparison with the next
emission. diff records any mismatch among the bits already compared. -/
structure Node where
  q : State
  a : Nat
  t : Nat
  r : Nat
  prev : Nat
  diff : Bool
  deriving DecidableEq

def start (c : Nat) (s : Reader) (b : Nat) : Node :=
  ⟨next c 0 (low b), advance s 0 b, 0, 0, b, false⟩

def push (s : Reader) (p : Node) (q : State) (b d : Nat) : Node :=
  let t := advance s p.t d
  ⟨q, advance s p.a b, t, if d = 1 then t else p.r, b, p.diff || p.prev != d⟩

def step (c : Nat) (s : Reader) (p : Node) (b : Nat) : Node :=
  push s p (next c p.q (low b)) b (out c p.q (low b))

/-- With no further 1, trim all zeros after the most recent 1. -/
def finish (s : Reader) (t r y : Nat) := if y = 0 then r else read s t y

theorem finish_step (s : Reader) (t r d y : Nat) (hd : d < 2) :
    finish s t r (d + 2*y) =
      finish s (advance s t d) (if d = 1 then advance s t d else r) y := by
  by_cases hy : y = 0
  · subst y
    rcases show d = 0 ∨ d = 1 by omega with h|h <;> subst d <;> simp [finish, read]
  rw [finish, if_neg (by omega), read_step _ _ _ (by omega),
      show (d+2*y)%2 = d by omega, show (d+2*y)/2 = y by omega, finish, if_neg hy]

/-- u and y are the remaining input and output. In moving mode a
difference must occur either below the cut or in the remaining words. -/
def TailLaw (g : Nat) (moving : Bool) (s : Reader) (p : Node) (u y : Nat) : Prop :=
  (moving = true → p.diff = true ∨ p.prev + 2*u ≠ y) →
    s.labels.getD (finish s p.t p.r y) 0 = (s.labels.getD (read s p.a u) 0 + 1) % g

instance (g : Nat) (moving : Bool) (s : Reader) (p : Node) (u y : Nat) :
    Decidable (TailLaw g moving s p u y) := by unfold TailLaw; infer_instance

def Closed (c g : Nat) (moving : Bool) (s : Reader) (tab : List Node) : Prop :=
  ∀ p ∈ tab, (p.prev = 1 → TailLaw g moving s p 0 (flush c p.q)) ∧
    ∀ b ∈ [0,1], step c s p b ∈ tab

instance (c g : Nat) (moving : Bool) (s : Reader) (tab : List Node) :
    Decidable (Closed c g moving s tab) := by unfold Closed; infer_instance

variable {c g : Nat} {moving : Bool} {s : Reader} {tab : List Node}

theorem TailLaw.back {p : Node} {q : State} {u d y : Nat} (hu : 0 < u) (hd : d < 2)
    (h : TailLaw g moving s (push s p q (u%2) d) (u/2) y) :
    TailLaw g moving s p u (d+2*y) := by
  intro guard
  rw [finish_step _ _ _ _ _ hd, read_step _ _ _ hu]
  apply h
  intro hm
  simp only [push, Bool.or_eq_true, bne_iff_ne]
  rcases guard hm with diff|ne
  · exact Or.inl (Or.inl diff)
  · by_cases he : p.prev = d
    · exact Or.inr (by omega)
    · exact Or.inl (Or.inr he)

theorem Closed.tail (h : Closed c g moving s tab) (hf : Flushes c)
    (u : Nat) (p : Node) (hp : p ∈ tab) (hu : 0 < u ∨ p.prev = 1) :
    TailLaw g moving s p u (scan c p.q u) := by
  induction u using Nat.strongRecOn generalizing p with
  | ind u ih =>
    obtain ⟨base, edges⟩ := h p hp
    by_cases hz : u = 0
    · subst u
      rw [scan_zero]
      exact base (by omega)
    have edge := edges (u%2) (by simp; omega)
    rw [step, show low (u%2) = low u by simp [low]] at edge
    have tail := ih (u/2) (by omega) _ edge (by simp only [push]; omega)
    rw [scan_step hf]
    exact tail.back (by omega) (Nat.mod_lt _ (by decide))

def Valid (c g : Nat) (moving : Bool) (s : Reader) (tab : List Node) : Prop :=
  Flushes c ∧ 2 ≤ g ∧ 0 < s.labels.length ∧ s.dest.length = 2*s.labels.length ∧
  (∀ a ∈ s.dest, a < s.labels.length) ∧ (∀ k ∈ s.labels, k < g) ∧
  (moving = true → tick c 0 ≠ 0 → label s (tick c 0) = (label s 0 + 1) % g) ∧
  (∀ b ∈ [0,1], start c s b ∈ tab) ∧ Closed c g moving s tab

instance (c g : Nat) (moving : Bool) (s : Reader) (tab : List Node) :
    Decidable (Valid c g moving s tab) := by unfold Valid; infer_instance

theorem Valid.label_lt (h : Valid c g moving s tab) (x : Nat) : label s x < g := by
  obtain ⟨_, hg, _, _, _, labels, _⟩ := h
  unfold label List.getD
  by_cases hi : read s 0 x < s.labels.length
  · rw [List.getElem?_eq_getElem hi]
    exact labels _ (List.getElem_mem ..)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact Nat.lt_of_lt_of_le (by decide) hg

theorem Valid.law (h : Valid c g moving s tab) (x : Nat)
    (guard : if moving then tick c x ≠ x else 0 < x) :
    label s (tick c x) = (label s x + 1) % g := by
  obtain ⟨hf, _, _, _, _, _, zero, roots, closed⟩ := h
  by_cases hx : x = 0
  · subst x
    split at guard
    · exact zero ‹_› guard
    · omega
  have root := roots (x%2) (by simp; omega)
  rw [start, show low (x%2) = low x by simp [low]] at root
  have tail := closed.tail hf (x/2) _ root (by simp only; omega)
  rw [tick_step hf, label, label, read_step s 0 x (by omega)]
  have startRead (y : Nat) : finish s 0 0 y = read s 0 y := by
    by_cases hy : y = 0
    · subst y; simp [finish, read]
    · rw [finish, if_neg hy]
  rw [← startRead]
  apply tail
  intro hm
  rw [if_pos hm, tick_step hf] at guard
  exact Or.inr (by simp only [Nat.mod_add_div]; exact Ne.symm guard)

theorem Valid.return_dvd (h : Valid c g moving s tab) (x n : Nat)
    (guards : ∀ i, i < n → if moving then tick c (run c x i) ≠ run c x i else 0 < run c x i)
    (ret : run c x n = x) : g ∣ n := by
  have phase (t : Nat) (ht : t ≤ n) : label s (run c x t) = (label s x + t) % g := by
    induction t with
    | zero => exact (Nat.mod_eq_of_lt (h.label_lt x)).symm
    | succ t ih =>
      rw [run, h.law _ (guards t ht), ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  have sum := Nat.mod_add_div (label s x + n) g
  rw [← phase n (Nat.le_refl n), ret] at sum
  exact ⟨_, (Nat.add_left_cancel sum).symm⟩

/-- A nonempty list of guarded steps. The last value maps back to the
first, so the repeated endpoint is omitted. Minimal period is immaterial. -/
def Witness (c : Nat) (moving : Bool) (xs : List Nat) : Prop :=
  xs ≠ [] ∧ xs.map (tick c) = xs.tail ++ [xs.headD 0] ∧
    ∀ x ∈ xs, if moving then tick c x ≠ x else 0 < x

instance (c : Nat) (moving : Bool) (xs : List Nat) :
    Decidable (Witness c moving xs) := by unfold Witness; infer_instance

/-- A witnessed return constrains every labeling obeying the clock law,
including labelings with no finite-state presentation. -/
theorem Witness.dvd {xs : List Nat} (hw : Witness c moving xs) (f : Nat → Nat)
    (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, (if moving then tick c x ≠ x else 0 < x) →
      f (tick c x) = (f x + 1) % g) : g ∣ xs.length := by
  obtain ⟨nonempty, edges, guards⟩ := hw
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs =>
    have path (a : Nat) (ys : List Nat)
        (steps : (a :: ys).map (tick c) = ys ++ [x])
        (safe : ∀ z ∈ a :: ys, if moving then tick c z ≠ z else 0 < z) :
        (f a + (a :: ys).length) % g = f x := by
      induction ys generalizing a with
      | nil =>
        have last : tick c a = x := (List.cons.inj steps).1
        rw [List.length_cons, List.length_nil, ← law a (safe a (by simp)), last]
      | cons b ys ih =>
        obtain ⟨first, rest⟩ := List.cons.inj steps
        have increment := law a (safe a (by simp))
        rw [first] at increment
        rw [List.length_cons, Nat.add_comm (b :: ys).length, ← Nat.add_assoc,
          ← Nat.mod_add_mod, ← increment]
        exact ih b rest (fun z hz => safe z (List.mem_cons_of_mem _ hz))
    rcases Nat.mod_eq_iff.mp (path x xs edges guards) with zero | ⟨_, k, hk⟩
    · omega
    · rw [Nat.add_comm (g*k)] at hk
      exact ⟨k, Nat.add_left_cancel hk⟩

end OELClock
