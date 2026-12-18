import SmallMachineBound

/-!
# A bound by induction across wires

For a given wire we bound the set of states reaching it over *all* times.
If the current state determines the output, the next value of this wire
depends only on its old value and the state entering it. A finite list
of state sets can then propagate this invariant through arbitrary inputs.
-/

namespace SmallMachineColumn
open SmallMachineSlow SmallMachineBound

abbrev Family := List (List State)

/-- For each starting bit, choose whether it stays fixed or may change.
The successor set must contain every possible next state. At the start
of a zero tail it must also be able to flush in at most one bit. -/
def Good (c : Nat) (V : Family) : Prop :=
  Flushes c ∧ (∀ q b, out c q b = out c q 0) ∧
  (∃ s ∈ V, (0 : State) ∈ s) ∧
  ∀ s ∈ V, ∀ b : Bit, ∃ t ∈ V, ∃ free : Bool,
    (b = 0 → ∀ r ∈ t, flush c r < 2) ∧
    ∀ q ∈ s, ∀ a : Bit, a = b ∨ free = true →
      next c q a ∈ t ∧ (out c (next c q a) 0 = b.val ∨ free = true)

set_option synthInstance.maxSize 4096 in
instance (c : Nat) (V : Family) : Decidable (Good c V) := by
  unfold Good; infer_instance

variable {c : Nat} {V : Family}

/-- A time series of suffixes. The incoming state may vary at every tick. -/
def Evolves (c : Nat) (Q : Nat → State) (X : Nat → Nat) : Prop :=
  ∀ i, X (i+1) = scan c (Q i) (X i) / 2

theorem Good.pass (h : Good c V) {s : List State} (hs : s ∈ V)
    {Q : Nat → State} {X : Nat → Nat} (hq : ∀ i, Q i ∈ s) (hx : Evolves c Q X) :
    ∃ t ∈ V, ∃ R : Nat → State, (∀ i, R i ∈ t) ∧
      Evolves c R (fun i => X i / 2) ∧
      (X 0 = 0 → ∀ i, X i < 2) := by
  let R (i : Nat) := next c (Q i) (low (X i))
  have step (i : Nat) : X (i+1) = scan c (R i) (X i / 2) := by
    rw [hx i, scan_step h.1]
    have : out c (Q i) (low (X i)) < 2 := Nat.mod_lt _ (by decide)
    unfold R
    omega
  have bit (i : Nat) : (low (X (i+1))).val = out c (R i) 0 := by
    rw [step, scan_step h.1, h.2.1]
    have : out c (R i) 0 < 2 := Nat.mod_lt _ (by decide)
    simp only [low, Fin.val_mk]
    omega
  obtain ⟨t,ht,free,tail,row⟩ := h.2.2.2 s hs (low (X 0))
  have allowed (i : Nat) : low (X i) = low (X 0) ∨ free = true := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rcases (row _ (hq i) _ ih).2 with a | a
      · exact Or.inl (Fin.ext ((bit i).trans a))
      · exact Or.inr a
  have hr (i : Nat) : R i ∈ t := (row _ (hq i) _ (allowed i)).1
  refine ⟨t,ht,R,hr,fun i => congrArg (· / 2) (step i),?_⟩
  intro z i
  induction i with
  | zero => omega
  | succ i ih =>
    rw [step, show X i / 2 = 0 by omega, scan_zero]
    exact tail (by rw [z]; rfl) _ (hr i)

theorem Good.bound (h : Good c V) (n : Nat) {s : List State} (hs : s ∈ V)
    {Q : Nat → State} {X : Nat → Nat} (hq : ∀ i, Q i ∈ s) (hx : Evolves c Q X)
    (small : X 0 < 2^n) : ∀ i, X i < 2^(n+1) := by
  induction n generalizing s Q X with
  | zero =>
    rw [Nat.pow_zero] at small
    exact (h.pass hs hq hx).elim fun _ ht =>
      ht.2.elim fun _ hr => hr.2.2 (by omega)
  | succ n ih =>
    obtain ⟨t,ht,R,hr,hy,_⟩ := h.pass hs hq hx
    rw [Nat.pow_succ] at small
    intro i
    have le : X i / 2 < 2^(n+1) := ih ht hr hy (show X 0 / 2 < 2^n by omega) i
    rw [Nat.pow_succ _ (n+1)]
    omega

def codes := [6045, 25569, 40584]

theorem checked {c : Nat} (mem : c ∈ codes) : ∃ V, Good c V := by
  simp [codes] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨[[0,1],[1,2]], by decide +kernel⟩
  · exact ⟨[[0,2],[0,1]], by decide +kernel⟩
  · exact ⟨[[1,2],[0,2]], by decide +kernel⟩

theorem one_extra {c x n : Nat} (mem : c ∈ codes) (small : x < 2^n) :
    ∀ i, run c x i < 2^(n+1) := by
  obtain ⟨V,h⟩ := checked mem
  obtain ⟨s,hs,zero⟩ := h.2.2.1
  exact h.bound n hs (Q := fun _ => 0) (X := run c x) (fun _ => zero)
    (fun _ => rfl) small

theorem every_code {c : Nat} (mem : c ∈ codes) : Cycles c := by
  obtain ⟨V,h⟩ := checked mem
  exact ⟨h.1,fun x => repeat_of_bounded
    ⟨2^(x+1),fun i => Nat.le_of_lt (one_extra mem (x := x) Nat.lt_two_pow_self i)⟩⟩

end SmallMachineColumn
