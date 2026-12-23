import SmallMachine13814Barrier

/-! # Barrier motion and the height of a W stack -/

namespace SmallMachine13814.Sync
open SmallMachineSlow

/-- Choose a least realized natural number without assuming decidability. -/
theorem least_value {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m < n, P m
    · obtain ⟨m,lt,hm⟩ := smaller
      exact ih m lt hm
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_gt (fun lt => smaller ⟨m,lt,hm⟩)⟩

private theorem exists_barrier (p : Pair) : ∃ b, Barrier p b := by
  have hit : ∃ b, Frozen p b ∧ wire p b = 0 := by
    have far (j : Nat) (h : p.2 ≤ j) : wire p j = 0 := by
      unfold wire
      rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)]
      rfl
    by_cases f : Frozen p p.2
    · exact ⟨p.2,f,far _ (by omega)⟩
    · exact ⟨p.2+1,(frozen_succ ..).mpr f,far _ (by omega)⟩
  obtain ⟨b,⟨fb,z⟩,first⟩ := least_value hit
  refine ⟨b,fb,z,?_⟩
  intro j lt f
  have nz : wire p j ≠ 0 := fun e => Nat.not_le_of_gt lt (first _ ⟨f,e⟩)
  exact (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) _ nz

noncomputable def height (p : Pair) : Nat := Classical.choose (exists_barrier p)

theorem height_spec (p : Pair) : Barrier p (height p) :=
  Classical.choose_spec (exists_barrier p)

theorem height_eq {p : Pair} {b : Nat} (h : Barrier p b) : height p = b := by
  have a := height_spec p
  rcases Nat.lt_trichotomy (height p) b with l|l|l
  · have := h.2.2 _ l a.1
    rw [a.2.1] at this
    contradiction
  · exact l
  · have := a.2.2 _ l h.1
    rw [h.2.1] at this
    contradiction

theorem arrival {p : Pair} {b : Nat} (h : Barrier p b) :
    atCell p b = 1 ∨ atCell p b = 2 := (cell_states h (Nat.le_refl b)).1 h.1

private theorem below {p : Pair} {b j : Nat} (h : Barrier p b)
    (lt : j+1 < b) (f : Frozen (step p) j) : wire (step p) j = 1 := by
  have old := (frozen_step ..).mp f
  apply Fin.ext
  rw [wire_step, h.2.2 _ lt old]
  rcases (cell_states h (Nat.le_of_lt lt)).1 old with e|e <;> rw [e] <;> decide

theorem barrier_C {p : Pair} {b : Nat} (h : Barrier p b) (a : atCell p b = 2) :
    0 < b ∧ Barrier (step p) (b-1) := by
  have pos : 0 < b := by
    by_cases z : b = 0
    · subst b
      exact False.elim ((show ∀ i : Phase, scanner i ≠ 2 by decide) p.1 a)
    · omega
  have eq : b-1+1 = b := by omega
  refine ⟨pos, (frozen_step ..).mpr (eq.symm ▸ h.1), ?_, fun j lt => below h (by omega)⟩
  apply Fin.ext
  rw [wire_step, eq, a, h.2.1]
  rfl

private theorem after_zero {p : Pair} {b : Nat} (h : Barrier p b) :
    atCell p (b+1) = 2 := by
  rw [atCell_succ, h.2.1]
  rcases arrival h with a|a <;> rw [a] <;> rfl

private theorem top_zero {p : Pair} {b j : Nat} (top : ¬ Wall p b) (le : b ≤ j) :
    p.2 / 2^j = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold Wall at top
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.eq_zero_of_not_pos top, Nat.zero_div]

theorem top_wire {p : Pair} {b j : Nat} (top : ¬ Wall p b) (le : b ≤ j) :
    wire p j = 0 := by rw [wire, top_zero top le]; rfl

/-- A B arrival fills the barrier. The next frozen cell is zero
provided this is not the exceptional E transition. -/
theorem barrier_B {p : Pair} {b : Nat} (h : Barrier p b) (a : atCell p b = 1)
    (safe : Wall p b → wire p (b+1) = 1) : Barrier (step p) (b+1) := by
  refine ⟨(frozen_step ..).mpr (by rw [frozen_succ, frozen_succ]; exact fun nf => nf h.1),?_,?_⟩
  · apply Fin.ext
    rw [wire_step, atCell_succ p (b+1), after_zero h]
    by_cases wall : Wall p b
    · rw [safe wall]
      exact (show ∀ x : Bit, out 13814 (next 13814 2 1) x = 0 by decide) _
    · rw [top_wire wall (by omega), top_wire wall (by omega)]
      rfl
  · intro j lt f
    have old := (frozen_step ..).mp f
    by_cases e : j+1 = b
    · apply Fin.ext
      rw [wire_step,e,a,h.2.1]
      rfl
    · have := h.1
      unfold Frozen at this old
      exact below h (by omega) f

/-- With no one above the barrier, that situation persists. -/
theorem top_stays {p : Pair} (top : ¬ Wall p (height p)) :
    ¬ Wall (step p) (height (step p)) := by
  have h := height_spec p
  unfold Wall
  rw [scan_suffix_step]
  rcases arrival h with a|a
  · rw [height_eq (barrier_B h a (fun w => absurd w top)),
      atCell_succ, after_zero h, top_wire top (by omega), top_zero top (by omega), scan_zero]
    decide
  · obtain ⟨pos,hc⟩ := barrier_C h a
    rw [height_eq hc, show height p-1+1 = height p by omega, a,
      top_zero top (Nat.le_refl _), scan_zero]
    decide

private theorem first_five {p : Pair} {j : Nat} (lt : j < 5)
    (f : Frozen (lower .w p) j) : wire (lower .w p) j = 1 := by
  have table : ∀ i : Phase, ∀ k : Fin 5,
      (i.val+k.val)%2 = 1 → W i / 2^k.val % 2 = 1 := by decide
  let i := (lower .w p).1
  have bit : W i / 2^j % 2 = 1 := table i ⟨j,lt⟩ f
  apply Fin.ext
  change (W i + 32*p.2) / 2^j % 2 = 1
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow] at * <;> omega

/-- Adding a W puts five more positions below the first frozen zero. -/
theorem height_W (p : Pair) : 5 + height p ≤ height (lower .w p) := by
  let r := lower .w p
  have hr := height_spec r
  have five : 5 ≤ height r := by
    apply Nat.le_of_not_gt
    intro lt
    have eq := first_five lt hr.1
    rw [hr.2.1] at eq
    contradiction
  obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le five
  have ff : Frozen p j := by
    have f := hr.1
    rw [ej] at f
    have par : (r.1.val+5)%2 = p.1.val%2 :=
      (show ∀ i : Phase, ((i-3).val+5)%2 = i.val%2 by decide) p.1
    unfold Frozen at *
    omega
  have z : wire p j = 0 := by
    have z := hr.2.1
    have sm := (show ∀ i : Phase, W i < 32 by decide) r.1
    have div : r.2 / 2^5 = p.2 := by
      change (W r.1 + 32*p.2) / 32 = p.2
      omega
    rw [ej, wire, Nat.pow_add, ← Nat.div_div_eq_div_mul, div] at z
    exact z
  change 5 + height p ≤ height r
  rw [ej]
  apply Nat.add_le_add_left
  apply Nat.le_of_not_gt
  intro lt
  have e := (height_spec p).2.2 _ lt ff
  rw [z] at e
  contradiction

end SmallMachine13814.Sync
