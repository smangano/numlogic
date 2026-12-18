import Lattice2465Search

/-!
Every A tick has an odd witness. The witness masks record the parity
of each coordinate on just the A ticks, with the most recent bit first.
-/

namespace Lattice2465

variable {n : Nat}

def mask (c : Cycle n) (i : Fin n) : Nat → Nat
  | 0 => 0
  | t+1 => if c.active t then mask c i t * 2 + c.v t i % 2 else mask c i t

/-- The bit of every past A tick is set by at least one coordinate. -/
private theorem witness (c : Cycle n) (t j : Nat) (hj : j < c.a t) :
    ∃ i, (mask c i t).testBit j = true := by
  induction t generalizing j with
  | zero => simp [c.count0] at hj
  | succ t ih =>
    rw [c.count] at hj
    by_cases h : c.active t = true
    · rw [if_pos h] at hj
      cases j with
      | zero =>
        obtain ⟨i, hi⟩ := (c.branch t).mp h
        refine ⟨i, ?_⟩
        rw [mask, if_pos h, ← Nat.mod_two_eq_one_iff_testBit_zero]
        omega
      | succ j =>
        obtain ⟨i, hi⟩ := ih j (by omega)
        refine ⟨i, ?_⟩
        rw [mask, if_pos h, Nat.testBit_succ,
          show (mask c i t * 2 + c.v t i % 2) / 2 = mask c i t by omega]
        exact hi
    · rw [if_neg h] at hj
      obtain ⟨i, hi⟩ := ih j hj
      exact ⟨i, by rw [mask, if_neg h, hi]⟩

private theorem bit_cover {r : Row} {rs : List Row} {j : Nat}
    (hr : r ∈ rs) (hb : r.bits.testBit j = true) : (cover rs).testBit j = true := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rw [cover, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hr with h | h
    · exact .inl (h ▸ hb)
    · exact .inr (ih h)

/-- If all actual coordinates are represented, no active tick can have
lost all witnesses, even when the row list contains additional candidates. -/
theorem all_covered (c : Cycle n) (t : Nat) (rs : List Row)
    (h : ∀ i, ∃ r ∈ rs, r.bits = mask c i t) :
    (cover rs &&& (2 ^ c.a t - 1)) = 2 ^ c.a t - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < c.a t
  · obtain ⟨i, hi⟩ := witness c t j hj
    obtain ⟨r, hr, eq⟩ := h i
    rw [bit_cover hr (eq.symm ▸ hi), Bool.true_and]
  · simp [hj]

end Lattice2465
