import SmallMachineConservationReader

/-!
# Claude's S1 · uniform mean price change

The input is uniform over all numbers below 2^(n+1), including zero.
Every low n-bit output frame is equally likely. Price the two frames
first, then remove padding, charge the flush and pay the end weights.
No hypothesis on a time average or a price inequality is needed.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit)
open SmallMachineRegular (width)
noncomputable section

variable {Q R : Type}

/-- Dependence only on the lowest n bits. -/
def LocalAt (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y : ℕ, x % 2^n = y % 2^n → f x = f y

theorem LocalAt.bit {n : ℕ} {f : ℕ → ℝ} (h : LocalAt (n+1) f) (b : Bit) :
    LocalAt n (fun x => f (2*x+b.val)) := by
  intro x y e
  apply h
  rw [Nat.pow_succ', Nat.add_mod, Nat.mul_mod_mul_left, e,
    Nat.add_mod (2*y), Nat.mul_mod_mul_left]

theorem Reader.local_frame (P : Reader R) (r : R) (n : ℕ) :
    LocalAt n (P.frame r n) := by
  intro x y h
  rw [← P.frame_mod r n x, h, P.frame_mod]

/-- For each incoming state the low output bits are uniform. -/
theorem Scanner.avg_scan (S : Scanner Q) (q : Q) (n : ℕ) (f : ℕ → ℝ)
    (hf : LocalAt n f) : avg n (fun x => f (S.scan q x)) = avg n f := by
  induction n generalizing q f with
  | zero =>
    rw [avg_zero, avg_zero]
    exact hf _ _ (by simp [Nat.mod_one])
  | succ n ih =>
    have pair (b : Bit) :
        avg n (fun x => f (S.scan q (2*x+b.val))) =
          avg n (fun x => f (2*x+(S.emit q b).val)) := by
      simp only [S.rule]
      exact ih _ _ (hf.bit (S.emit q b))
    rw [avg_succ, avg_succ n f]
    have e := pair 0
    have o := pair 1
    rcases S.either_order q with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rw [a] at e <;> rw [b] at o <;>
      simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at e o <;>
      rw [e, o]
    rw [add_comm]

theorem Scanner.avg_tick (S : Scanner Q) (n : ℕ) (f : ℕ → ℝ)
    (hf : LocalAt n f) : avg (n+1) (fun x => f (S.tick x)) = avg n f := by
  have pair (b : Bit) : avg n (fun x => f (S.tick (2*x+b.val))) = avg n f := by
    simp only [S.tick_bit]
    exact S.avg_scan _ _ _ hf
  have e := pair 0
  have o := pair 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at e o
  rw [avg_succ, e, o]
  ring

namespace Reader
variable {P : Reader R} {W : ℝ}

/-- Adding one uniformly random high bit changes the expected frame
price by at most the single-cell bound. -/
theorem Bounded.avg_step (h : P.Bounded W) (r : R) (n : ℕ) :
    |avg (n+1) (P.frame r (n+1)) - avg n (P.frame r n)| ≤ W := by
  have same : avg (n+1) (P.frame r n) = avg n (P.frame r n) := by
    have eq : (fun x => P.frame r n (2^n + x)) = P.frame r n := by
      funext x
      apply P.local_frame
      simp
    rw [avg_halves, eq]
    ring
  rw [← same, ← avg_sub]
  refine (abs_avg_le _ _).trans ?_
  exact (avg_le (g := fun _ => W) (fun x _ => h.frame_step r n x)).trans_eq (avg_const _ _)

/-- Expected cost of changing from the frame convention to the canonical
word. The argument works for either the input or the tick output. -/
private theorem Bounded.avg_gap (h : P.Bounded W) (N n d : ℕ) (T : ℕ → ℕ)
    (hw : ∀ x, x < 2^N → T x < 2^(n+d))
    (hp : avg N (fun x => (pad n (T x) : ℝ)) ≤ 1) :
    |avg N (fun x => P.value (T x)) - avg N (fun x => P.frame P.start n (T x))| ≤
      ((d : ℝ)+2)*W := by
  rw [← avg_sub]
  refine (abs_avg_le _ _).trans ?_
  refine (avg_le (g := fun x => ((pad n (T x) : ℝ) + d + 1) * W) ?_).trans ?_
  · intro x hx
    have hmod : width (T x % 2^n) ≤ width (T x) := by
      rw [width_le_iff]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ((width_le_iff _ _).mp (Nat.le_refl _))
    exact h.gap P.start n (T x) (pad n (T x)) d (by unfold pad; omega)
      ((width_le_iff _ _).mpr (hw x hx))
  · rw [avg_mul, avg_add, avg_add, avg_const, avg_const]
    exact mul_le_mul_of_nonneg_right (by linarith) h.nonneg

end Reader

/-- S1. For any bounded real weights the absolute change of the mean
price is bounded independently of n. The absolute value is *outside*
the mean. No assumption that P is monotone. -/
theorem S1 (S : Scanner Q) (P : Reader R) {c : ℕ} {W : ℝ}
    (hc : S.FlushBound c) (h : P.Bounded W) (n : ℕ) :
    |avg (n+1) (fun x => P.value x - P.value (S.tick x))| ≤ ((c:ℝ)+5)*W := by
  have hi := h.avg_gap (n+1) (n+1) 0 id (fun _ hx => hx) (avg_pad (n+1))
  have ho := h.avg_gap (n+1) n c S.tick (S.tick_lt hc n) (by
    rw [S.avg_tick n (fun x => (pad n x : ℝ)) (by
      intro x y e
      simp only [pad, e])]
    exact avg_pad n)
  rw [S.avg_tick n _ (P.local_frame P.start n)] at ho
  simp only [id_eq, Nat.cast_zero] at hi
  rw [avg_sub]
  have mid := h.avg_step P.start n
  rw [abs_le] at hi ho mid ⊢
  constructor <;> linarith
end
end SmallMachineConservation
