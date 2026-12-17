import SmallMachineRankShiftCount

/-!
# Why the order must remain fixed across widths

Two strict two-tier orders suffice if one bit of advice can choose
which order to use at the starting width. Each order separately is
transitive, well founded and read by four states. Applying the two
orders alternately does not give a well-founded order.
-/
namespace SmallMachineRank.Entropy.Advice
open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower

def bit (n : ℕ) : Fin 2 := ⟨n%2,by omega⟩

/-- All widths of the selected parity are above all other widths. -/
def R (b : Fin 2) (x y : ℕ) : Prop := width x % 2 = b.val ∧ width y % 2 ≠ b.val

theorem trans (b : Fin 2) : Trans (R b) :=
  fun _ _ _ _ _ _ h g => False.elim (h.2 g.1)

theorem wf (b : Fin 2) : WellFounded (Edge (R b)) := by
  refine ⟨fun _ => Acc.intro _ fun _ h => Acc.intro _ fun _ g => ?_⟩
  exact False.elim (h.2.2.2 g.2.2.1)

private def pack (i j : ℕ) : Fin 4 := ⟨i%2 + 2*(j%2),by omega⟩

/-- Toggle the corresponding bit of the state for each live track. -/
def reader (b : Fin 2) : DFA Bool 4 :=
  ⟨pack 0 0,
   fun s x y => pack (s.val%2+x.isSome.toNat) (s.val/2+y.isSome.toNat),
   fun s => s.val%2 = b.val ∧ s.val/2 ≠ b.val⟩

private theorem read (b : Fin 2) (i j : ℕ) (u v : List Bool) :
    scan (reader b) (pack i j) u v = pack (i+u.length) (j+v.length) := by
  have step (a c : Option Bool) (p q : ℕ) :
      (reader b).step (pack p q) a c = pack (p+a.isSome.toNat) (q+c.isSome.toNat) := by
    apply Fin.ext
    simp only [reader,pack]
    omega
  induction u generalizing v i j with
  | nil =>
    induction v generalizing i j with
    | nil => rfl
    | cons y v ih =>
      change scan _ ((reader b).step (pack i j) none (some y)) [] v = _
      rw [step,ih]
      simp [Nat.add_assoc,Nat.add_comm 1]
  | cons x u ih =>
    cases v with
    | nil =>
      have left (s : Fin 4) : scan (reader b) s (x::u) [] =
          scan (reader b) ((reader b).step s (some x) none) u [] := by cases u <;> rfl
      rw [left,step,ih]
      simp [Nat.add_assoc,Nat.add_comm 1]
    | cons y v =>
      rw [scan,step,ih]
      simp [Nat.add_assoc,Nat.add_comm 1]

theorem accepts (b : Fin 2) (x y : ℕ) :
    (reader b).Accepts (bits x) y ↔ R b x y := by
  change (reader b).final (scan (reader b) (pack 0 0) (bits x) (bits y)) ↔ _
  rw [read,bits_length,bits_length]
  simp only [reader,pack,R,Nat.zero_add]
  omega

theorem regular (b : Fin 2) : Regular (R b) :=
  ⟨4,reader b,fun x y _ _ => accepts b x y⟩

private theorem unchanged {x : ℕ} (pos : 0 < x) (same : width (rule false x) = width x) :
    2*rule false x = 3*x+1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [rule,if_pos h,width.eq_1 x,if_neg (by omega)] at same
    omega
  rw [show x = 2*(x/2)+1 by omega,shortcut]
  omega

/-- A halving loses a bit. Two consecutive odd ticks more than double
the input, so a width change is inevitable by the second tick. -/
theorem two_ticks (x : ℕ) (pos : 0 < x) :
    ∃ t, 0 < t ∧ t ≤ 2 ∧ R (bit (width x)) x (Nat.repeat (rule false) t x) := by
  have first := collatz_unit x
  by_cases eq : width (rule false x) = width x
  · refine ⟨2,by decide,le_refl _,rfl,?_⟩
    change width (rule false (rule false x)) % 2 ≠ width x % 2
    intro same
    have second := collatz_unit (rule false x)
    have one := unchanged pos eq
    have two := unchanged (by omega : 0 < rule false x) (by omega)
    have larger := width_mono (show 2*x ≤ rule false (rule false x) by omega)
    rw [width.eq_1 (2*x),if_neg (by omega),show 2*x/2 = x by omega] at larger
    omega
  refine ⟨1,by decide,by decide,rfl,?_⟩
  change width (rule false x) % 2 ≠ width x % 2
  omega

/-- One bit depending only on width eliminates every failure, for
every cutoff. Each test keeps its chosen order for the entire window. -/
theorem no_failures (cut n : ℕ) : failures (R (bit n)) cut n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨size,high,no_drop⟩ := mem_failures.mp hx
  have pos : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le cut) (high 0 (Nat.zero_le n))
  subst n
  by_cases one : width x = 1
  · have e := (width_one pos).mp one
    subst x
    exact no_drop 1 (by decide) one.ge (by unfold R; decide +kernel)
  obtain ⟨t,ht,le,drop⟩ := two_ticks x pos
  have := width_pos.mpr pos
  exact no_drop t ht (by omega) drop

/-- Discarding the advice produces a two-cycle even away from the
positive Collatz cycle. -/
theorem incompatible : R 0 3 4 ∧ R 1 4 3 := by unfold R; decide +kernel

end SmallMachineRank.Entropy.Advice
