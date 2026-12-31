import OELPrice

/-! A weighted sum of finitely many failed comparisons can reject all multisets
of extra terms at a given stride. Only the certificate is checked here. -/
namespace D222
open SmallMachineSlow OELPrice

/-- Terms 0,1 count digits. The remaining terms are triples of tests for zero,
one and end, ordered by register then by register value. Event 2 denotes end. -/
def unitCost (term last idx parity : Nat) (q : State) (event : Nat) : Nat :=
  if term < 2 then if term = event then 1 else 0
  else
    let k := (term-2)/3
    let active := if k < 2 then last else if k < 4 then 2+idx
                  else if k < 6 then 4+parity else 6+q.val
    if k = active ∧ (term-2)%3 = event then 1 else 0

def countFrom (c term last idx parity : Nat) (q : State) (x : Nat) : Nat :=
  if x = 0 then unitCost term last idx parity q 2
  else
    let b := x%2
    unitCost term last idx parity q b +
      countFrom c term b (1-idx) ((parity+b)%2) (SmallMachineSlow.next c q (low x)) (x/2)
termination_by x
decreasing_by omega

def tally (c i x : Nat) : Nat := countFrom c i 0 0 0 0 x

/-- A list with repeats represents arbitrary natural multiplicities. -/
def measure (c : Nat) : List (Fin 29) → Nat → Nat
  | [], x => width x
  | i::is, x => tally c i.val x + measure c is x

abbrev Sample := List (Nat × Nat)

def total (f : Nat → Nat) : Sample → Nat
  | [] => 0
  | (x,w)::xs => w*f x + total f xs

def later (c g : Nat) (f : Nat → Nat) (x : Nat) : Nat := f (run c x g)

def Witness (c g : Nat) (xs : Sample) : Prop :=
  total width xs < total (later c g width) xs ∧
    ∀ i : Fin 29, total (tally c i.val) xs ≤ total (later c g (tally c i.val)) xs

instance (c g : Nat) (xs : Sample) : Decidable (Witness c g xs) := by
  unfold Witness
  infer_instance

private theorem add_total (f h : Nat → Nat) (xs : Sample) :
    total (fun x => f x + h x) xs = total f xs + total h xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    simp only [total, ih, Nat.mul_add]
    omega

private theorem total_mono {f h : Nat → Nat} (le : ∀ x, f x ≤ h x) (xs : Sample) :
    total f xs ≤ total h xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    exact Nat.add_le_add (Nat.mul_le_mul_left w (le x)) ih

/-- No bound on formula size. A witness defeats this comparison only. -/
theorem impossible {c g : Nat} {xs : Sample} (w : Witness c g xs) (l : List (Fin 29)) :
    ¬ ∀ x, measure c l (run c x g) ≤ measure c l x := by
  have gain : total (measure c l) xs < total (later c g (measure c l)) xs := by
    induction l with
    | nil => exact w.1
    | cons i is ih =>
      change total (fun x => tally c i.val x + measure c is x) xs <
        total (fun x => later c g (tally c i.val) x + later c g (measure c is) x) xs
      rw [add_total, add_total]
      exact Nat.add_lt_add_of_le_of_lt (w.2 i) ih
  intro le
  exact Nat.not_lt.mpr (total_mono (f := later c g (measure c l)) (h := measure c l) le xs) gain

end D222
