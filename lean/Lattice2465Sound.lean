import Lattice2465Masks
import Lattice2465Phase
import Lattice2465Integer

/-!
# Soundness of the exhaustive check

A list of rows is allowed to contain extra candidates. The invariant is
one-sided. Every actual coordinate still has a row with its value, its
witness bits and (after tick 100) its value at the checkpoint. This also
handles coordinates that are repeated or identically zero.
-/
namespace Lattice2465

variable {n : Nat} (c : Cycle n)

def Represents (t : Nat) (rs : List Row) : Prop :=
  ∀ i, ∃ r ∈ rs, r.v = c.v t i ∧ r.bits = mask c i t ∧
    (100 < t → r.saved = c.v 100 i)

private theorem nextSaved {t : Nat} {r : Row} {i : Fin n}
    (v : r.v = c.v t i) (s : 100 < t → r.saved = c.v 100 i)
    (ht : 100 < t+1) : remember t r = c.v 100 i := by
  unfold remember
  split
  · next h => exact h ▸ v
  · exact s (by omega)

theorem upRep {t : Nat} {rs : List Row} (rep : Represents c t rs)
    (act : c.active t = true) : Represents c (t+1) (rs.map (up t)) := by
  intro i
  obtain ⟨r, mem, v, bits, s⟩ := rep i
  refine ⟨up t r, List.mem_map.mpr ⟨r, mem, rfl⟩, ?_, ?_, nextSaved c v s⟩
  · simp [up, c.step, act, v]
  · simp [up, mask, act, bits, v]

private theorem evenAt (t : Nat) (e : c.active t = false) (i : Fin n) :
    c.v t i % 2 = 0 := by
  have h : c.v t i % 2 ≠ 1 := by
    intro odd
    have := (c.branch t).mpr ⟨i, odd⟩
    simp [e] at this
  omega

theorem downRep {t : Nat} {rs : List Row} (rep : Represents c t rs)
    (e : c.active t = false) : Represents c (t+1) (halves t rs) := by
  intro i
  obtain ⟨r, mem, v, bits, s⟩ := rep i
  have kept : r ∈ rs.filter (fun z => z.v % 2 == 0) :=
    List.mem_filter.mpr ⟨mem, by simp [v, evenAt c t e i]⟩
  refine ⟨down t r, List.mem_map.mpr ⟨r, kept, rfl⟩, ?_, ?_, nextSaved c v s⟩
  · simp [down, c.step, e, v]
  · simp [down, mask, e, bits]

theorem witnesses {t : Nat} {rs : List Row} (rep : Represents c t rs) :
    covered (c.a t) rs = true := by
  unfold covered
  apply beq_iff_eq.mpr
  apply all_covered
  intro i
  obtain ⟨r, hr, _, b, _⟩ := rep i
  exact ⟨r, hr, b⟩

private theorem noShort (exactRatio : ExactRatio c) {t : Nat} {rs : List Row}
    (rep : Represents c t rs) :
    shortReturn t rs = false := by
  apply Classical.byContradiction
  intro h
  have hs : shortReturn t rs = true := by cases h' : shortReturn t rs <;> simp_all
  simp only [shortReturn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hs
  have ret : c.v 100 = c.v t := by
    funext i
    obtain ⟨r, mem, v, _, s⟩ := rep i
    exact (s hs.1.1).symm.trans ((hs.2 r mem).symm.trans v)
  have ratio := repeat_ratio c exactRatio ret
  have low := hs.1.1
  have high := hs.1.2
  omega

theorem cancel {u v i j : Nat} (h : u * 2^i ≤ v * 2^j) :
    (u <<< (i-j)) ≤ (v <<< (j-i)) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := min i j))
  rw [Nat.mul_assoc, Nat.mul_assoc v, ← Nat.pow_add, ← Nat.pow_add,
    show i-j + min i j = i by omega, show j-i + min i j = j by omega]
  exact h

/-- No amount of fuel can certify a node that still represents the cycle.
In particular, the chosen depth in the computation is never a hypothesis
on the period or a mathematical assumption about eventual termination. -/
private theorem survives (good : Good c) (ratio : ExactRatio c) (fuel t : Nat) (rs : List Row)
    (rep : Represents c t rs) :
    check (c.x 0 ^ 41) fuel t (c.a t) (c.x t) rs = false := by
  induction fuel generalizing t rs with
  | zero => rfl
  | succ fuel ih =>
    rw [check, noShort c ratio rep, Bool.false_or]
    cases h : c.active t with
    | true =>
      obtain ⟨i, odd⟩ := (c.branch t).mp h
      obtain ⟨r, mem, v, _, _⟩ := rep i
      have ha : rs.any (fun z => z.v % 2 == 1) = true :=
        List.any_eq_true.mpr ⟨r, mem, by simp [v, odd]⟩
      have hn := ih (t+1) _ (upRep c rep h)
      have hh : enough (c.x 0 ^ 41) (c.x (t+1)) (t+1) (c.a (t+1)) = true :=
        decide_eq_true (cancel (good.2.2 (t+1)))
      simp only [c.count t, c.maxstep t, h, ↓reduceIte] at hn hh
      simp only [ha, hh, hn, Bool.not_true, Bool.false_or, Bool.false_and]
    | false =>
      have ht : t ≠ 0 := by
        intro hz
        subst t
        simp [good.1] at h
      obtain ⟨i, hi⟩ := c.attains t
      have he : c.x t % 2 = 0 := by rw [← hi, evenAt c t h i]
      have newRep := downRep c rep h
      have hn := ih (t+1) _ newRep
      have hw := witnesses c newRep
      simp only [c.count t, c.maxstep t, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hn hw
      simp [ht, he, hw, hn]

private theorem start (good : Good c) (ratio : ExactRatio c) : root (c.x 0) = false := by
  have h := survives c good ratio 2300 0
  rw [c.count0] at h
  apply h
  intro i
  refine ⟨⟨c.v 0 i, 0, 0⟩, ?_, rfl, rfl, ?_⟩
  · exact List.mem_map.mpr ⟨c.v 0 i, List.mem_range.mpr (Nat.lt_succ_of_le (c.upper 0 i)), rfl⟩
  · omega

/-- The parallel evaluation has the same logical meaning as checking
each starting maximum separately. -/
theorem sweepRoot (h : sweep = true) (m : Nat) (hm : m ≤ 1191) : root m = true := by
  unfold sweep at h
  have each := List.all_eq_true.mp h
  exact each (Task.spawn (fun _ => root m))
    (List.mem_map.mpr ⟨m, List.mem_range.mpr (show m < 1192 by omega), rfl⟩)

/-- Kernel-checked implication separating the mathematical argument from
the single closed Boolean computation. -/
theorem exclusion_of_sweep (h : sweep = true) (z : Fin n → Int) (p : Nat)
    (hp : 0 < p) (closed : orbit z p = z) : 65 * evenCount z p ≠ 24 * p := by
  intro ratio
  obtain ⟨c, exactC⟩ := integerReduction z p hp closed ratio
  obtain ⟨d, good, exactD⟩ := choosePhase c exactC
  have yes := sweepRoot h (d.x 0) good.2.1
  exact Bool.false_ne_true ((start d good exactD).symm.trans yes)

end Lattice2465
