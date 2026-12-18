import SmallMachinePump

/-!
# A period doubles with every extra wire

See `paper/slow-growth-triple.md`. The inductive hypothesis concerns the
time series of states entering a suffix. Odd visit counts make the next
bit alternate between successive periods. Pairing the two periods passes
odd counts to the next suffix, so arbitrarily high bits eventually light.
-/

namespace SmallMachinePrefix
open SmallMachineSlow SmallMachinePump

def hit (q r : State) : Nat := if q = r then 1 else 0

/-- Local test for toggling at C and the paired visit-count identities. -/
def Rule (c : Nat) (B C : State) : Prop :=
  Flushes c ∧
  (∀ (q : State) (b : Bit), out c q b = out c q 0) ∧
  (∀ (q : State) (b : Bit), out c (next c q b) 0 = (b.val + hit q C) % 2) ∧
  (∀ (q : State) (b d : Bit), b ≠ d →
    hit (next c q b) B + hit (next c q d) B + hit q B = 1 ∧
    hit (next c q b) C + hit (next c q d) C = hit q B)

instance (c : Nat) (B C : State) : Decidable (Rule c B C) := by
  unfold Rule
  infer_instance

def suffix (c : Nat) (q : State) (x : Nat) := scan c q x / 2

variable {c : Nat} {B C : State}

theorem Rule.split (h : Rule c B C) (q : State) (x : Nat) :
    suffix c q x = (x%2 + hit q C)%2 + 2*suffix c (next c q (low x)) (x/2) := by
  have half : suffix c q x = scan c (next c q (low x)) (x/2) := by
    unfold suffix
    rw [scan_step h.1]
    have : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    omega
  have e := scan_step h.1 (next c q (low x)) (x/2)
  rw [h.2.1, h.2.2.1] at e
  have lo : (low x).val = x%2 := rfl
  rw [half]
  unfold suffix
  omega

def visits (Q : Nat → State) (r : State) : Nat → Nat
  | 0 => 0
  | t+1 => visits Q r t + hit (Q t) r

def Cycle (Q : Nat → State) (B C : State) (P : Nat) : Prop :=
  (∀ t, Q (P+t) = Q t) ∧ P%2 = 0 ∧
    visits Q B P % 2 = 1 ∧ visits Q C P % 2 = 1

variable {Q : Nat → State} {X : Nat → Nat} {P : Nat}

theorem Cycle.opposite (cy : Cycle Q B C P)
    (flip : ∀ t, X (t+1) % 2 = (X t%2 + hit (Q t) C)%2) (t : Nat) :
    low (X (P+t)) ≠ low (X t) := by
  have start (n : Nat) : X n % 2 = (X 0 + visits Q C n)%2 := by
    induction n with
    | zero => simp [visits]
    | succ n ih => rw [flip, visits]; omega
  have anti : X (P+t)%2 ≠ X t%2 := by
    induction t with
    | zero =>
      rw [Nat.add_zero]
      have := start P
      have := cy.2.2.2
      omega
    | succ t ih =>
      rw [← Nat.add_assoc, flip, flip t, cy.1]
      omega
  exact fun e => anti (congrArg Fin.val e)

def advance (c : Nat) (Q : Nat → State) (X : Nat → Nat) (t : Nat) :=
  next c (Q t) (low (X t))

theorem Cycle.double (cy : Cycle Q B C P) (h : Rule c B C)
    (flip : ∀ t, X (t+1) % 2 = (X t%2 + hit (Q t) C)%2) :
    Cycle (advance c Q X) B C (P+P) := by
  let R := advance c Q X
  have paired (n : Nat) :
      visits R B (P+n) + visits R B n + visits Q B n = visits R B P + n ∧
      visits R C (P+n) + visits R C n = visits R C P + visits Q B n := by
    induction n with
    | zero => simp [visits]
    | succ n ih =>
      have step :
          hit (R (P+n)) B + hit (R n) B + hit (Q n) B = 1 ∧
          hit (R (P+n)) C + hit (R n) C = hit (Q n) B := by
        unfold R advance
        rw [cy.1]
        exact h.2.2.2 _ _ _ (cy.opposite flip n)
      rw [← Nat.add_assoc]
      simp only [visits]
      omega
  refine ⟨?_,by omega,?_⟩
  · intro t
    have e : low (X (P+(P+t))) = low (X t) := by
      have h₁ := cy.opposite flip (P+t)
      have h₂ := cy.opposite flip t
      unfold Bit at *
      omega
    unfold advance
    rw [Nat.add_assoc, cy.1, cy.1, e]
  · change visits R B (P+P)%2 = 1 ∧ visits R C (P+P)%2 = 1
    have := paired P
    have := cy.2
    omega

theorem Cycle.unbounded {Q : Nat → State} {X : Nat → Nat} {P : Nat}
    (cy : Cycle Q B C P) (h : Rule c B C)
    (act : ∀ t, X (t+1) = suffix c (Q t) (X t)) (k : Nat) :
    ∃ t, k < X t := by
  have flip (t : Nat) : X (t+1) % 2 = (X t%2 + hit (Q t) C)%2 := by
    rw [act, h.split]
    omega
  cases k with
  | zero =>
    have ne := cy.opposite flip 0
    by_cases hz : X 0 = 0
    · refine ⟨P, Nat.pos_of_ne_zero ?_⟩
      intro e
      simp [e, hz] at ne
    · exact ⟨0, Nat.pos_of_ne_zero hz⟩
  | succ k =>
    have up (t : Nat) : X (t+1)/2 = suffix c (advance c Q X t) (X t/2) := by
      rw [act, h.split]
      unfold advance
      omega
    obtain ⟨t, ht⟩ := (cy.double h flip).unbounded h (X := fun t => X t / 2) up k
    exact ⟨t, by omega⟩
termination_by k

/-! ## Starting a two-phase cycle of low words -/

def edge (c : Nat) (q : State) (w v : Word) : Bool :=
  match w with
  | [] => false
  | b :: bs =>
    finish c (next c 0 b) bs == q &&
      emit c (next c 0 b) bs ++ [⟨out c q 0, Nat.mod_lt _ (by decide)⟩] == v

theorem edge_step (h : Rule c B C) {q : State} {w v : Word}
    (he : edge c q w v = true) (z : Nat) :
    tick c (put w z) = put v (suffix c q z) := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    simp only [edge, Bool.and_eq_true, beq_iff_eq] at he
    have div : put (b :: bs) z / 2 = put bs z := by rw [put]; omega
    rw [tick_step h.1, low_put, div, scan_put h.1, he.1, ← he.2, put_append]
    congr 1
    change scan c q z = out c q 0 + 2*(scan c q z / 2)
    have e := scan_step h.1 q z
    rw [h.2.1] at e
    have : out c q 0 < 2 := Nat.mod_lt _ (by decide)
    omega

def alternate (B C : State) (t : Nat) : State := if t % 2 = 0 then C else B

def upper (c : Nat) (Q : Nat → State) (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => suffix c (Q t) (upper c Q z t)

theorem alternating (h : Rule c B C) (hne : B ≠ C) (w v : Word)
    (hw : edge c C w v = true) (hv : edge c B v w = true) (z : Nat) :
    Escapes c (put w z) := by
  have cy : Cycle (alternate B C) B C 2 := by
    refine ⟨?_, by decide, ?_⟩
    · intro t
      unfold alternate
      rw [show (2+t)%2 = t%2 by omega]
    · simp [visits, alternate, hit, hne, Ne.symm hne]
  let X := upper c (alternate B C) z
  have shape (t : Nat) :
      run c (put w z) t = put (if t%2 = 0 then w else v) (X t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have step : X (t+1) = suffix c (alternate B C t) (X t) := rfl
      rw [run, ih, step]
      unfold alternate
      by_cases ht : t%2 = 0
      · rw [if_pos ht, if_pos ht, if_neg (by omega : (t+1)%2 ≠ 0)]
        exact edge_step h hw _
      · rw [if_neg ht, if_neg ht, if_pos (by omega : (t+1)%2 = 0)]
        exact edge_step h hv _
  apply unbounded_escapes
  intro k
  obtain ⟨t, ht⟩ := cy.unbounded h (X := X) (fun _ => rfl) k
  exact ⟨t, by rw [shape]; exact Nat.lt_of_lt_of_le ht (put_ge _ _)⟩

theorem prefix_12792 (z : Nat) : Escapes 12792 (put [1,1,0,1] z) :=
  alternating (show Rule 12792 1 2 by decide) (by decide)
    _ [1,1,1,1] (by decide) (by decide) z

theorem prefix_21165 (z : Nat) : Escapes 21165 (put [0,1] z) :=
  alternating (show Rule 21165 1 0 by decide) (by decide)
    _ [1,1] (by decide) (by decide) z

theorem prefix_24729 (z : Nat) : Escapes 24729 (put [1,0,1] z) :=
  alternating (show Rule 24729 0 2 by decide) (by decide)
    _ [1,1,1] (by decide) (by decide) z

theorem escape_12792 : Escapes 12792 11 := prefix_12792 0
theorem escape_21165 : Escapes 21165 2 := prefix_21165 0
theorem escape_24729 : Escapes 24729 5 := prefix_24729 0

end SmallMachinePrefix
