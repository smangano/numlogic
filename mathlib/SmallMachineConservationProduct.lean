import SmallMachineConservationGraph
import SmallMachineConservationMean
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Claude's S2 · conservation in the product of the scanner and two readers

The root is used exactly once. Its step consumes the first input bit
without charging the output reader, since the first emission is deleted.
Later edges charge the input reader minus the output reader. An end
charge is part of the canonical price, never a graph edge.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit)
noncomputable section
variable {Q R : Type}

/-- The joint state is (scanner, input reader, output reader) after the
first bit, or none at the start of the word. -/
abbrev Vertex (Q R : Type) := Option (Q × R × R)

def product (S : Scanner Q) (P : Reader R) : Graph (Vertex Q R) where
  step
    | none, b => some (S.step S.start b, P.step P.start b, P.start)
    | some (q,i,o), b => some (S.step q b, P.step i b, P.step o (S.emit q b))
  cost
    | none, b => P.pay P.start b
    | some (q,i,o), b => P.pay i b - P.pay o (S.emit q b)

variable (S : Scanner Q) (P : Reader R)

private theorem read_edge (q : Q) (i o : R) (b : Bit) :
    (product S P).step (some (q,i,o)) b =
      some (S.step q b, P.step i b, P.step o (S.emit q b)) := rfl

private theorem read_cost (q : Q) (i o : R) (b : Bit) :
    (product S P).cost (some (q,i,o)) b = P.pay i b - P.pay o (S.emit q b) := rfl

private theorem expected_step (i : R) (n : ℕ) :
    avg (n+1) (P.frame i (n+1)) =
      ((P.pay i 0 + avg n (P.frame (P.step i 0) n)) +
       (P.pay i 1 + avg n (P.frame (P.step i 1) n)))/2 := by
  have piece (b : Bit) : avg n (fun x => P.frame i (n+1) (2*x+b.val)) =
      P.pay i b + avg n (P.frame (P.step i b) n) := by
    simp only [P.frame_bit, avg_add, avg_const]
  have e := piece 0
  have o := piece 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at e o
  rw [avg_succ, e, o]

/-- On a uniform fixed-length continuation, either order of the two
emissions gives the same output average. -/
private theorem product_mean (q : Q) (i o : R) (n : ℕ) :
    (product S P).mean (some (q,i,o)) n =
      avg n (P.frame i n) - avg n (P.frame o n) := by
  induction n generalizing q i o with
  | zero => simp [Graph.mean, avg_zero, Reader.frame]
  | succ n ih =>
    rw [Graph.mean, expected_step, expected_step]
    simp only [read_edge, read_cost, ih]
    rcases S.either_order q with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> ring

theorem root_mean (n : ℕ) :
    (product S P).mean none (n+1) =
      avg (n+1) (P.frame P.start (n+1)) - avg n (P.frame P.start n) := by
  rw [Graph.mean, expected_step]
  have head (b : Bit) : (product S P).step none b =
      some (S.step S.start b, P.step P.start b, P.start) := rfl
  have charge (b : Bit) : (product S P).cost none b = P.pay P.start b := rfl
  simp only [head, charge, product_mean]
  ring

variable {S P} {c : ℕ} {W : ℝ}

/-- End any path by choosing an input bit that emits 1 and then writing
a final input 1. Both words are canonical past the path, even if the
path itself ends in arbitrarily many zeros. -/
private theorem complete_path (hc : S.FlushBound c) (h : P.Bounded W)
    (q : Q) (i o : R) (w : List Bit) :
    ∃ x : ℕ, 0 < x ∧ 0 < S.scan q x ∧
      P.price i x - P.price o (S.scan q x) ≤
      (product S P).total (some (q,i,o)) w + ((c:ℝ)+6)*W := by
  induction w generalizing q i o with
  | nil =>
    obtain ⟨b,hb⟩ : ∃ b, S.emit q b = 1 := by
      rcases S.either_order q with ⟨_,h1⟩ | ⟨h0,_⟩
      · exact ⟨1,h1⟩
      · exact ⟨0,h0⟩
    have hs : 0 < S.scan q (2*1+b.val) := by rw [S.rule, hb]; omega
    refine ⟨2*1+b.val, by omega, hs, ?_⟩
    have hx : 2*1+b.val < 2^2 := by omega
    have left := h.price_le i _ 2 ((width_le_iff _ _).mpr hx)
    have right := h.price_le o _ (2+c) ((width_le_iff _ _).mpr (S.scan_lt hc q 2 _ hx))
    rw [Graph.total]
    push_cast at left right
    linarith [(abs_le.mp left).2, (abs_le.mp right).1]
  | cons b w ih =>
    obtain ⟨x,hx,hy,le⟩ := ih (S.step q b) (P.step i b) (P.step o (S.emit q b))
    refine ⟨2*x+b.val, by omega, by rw [S.rule]; omega, ?_⟩
    rw [Graph.total, P.price_bit _ b x (by omega), S.rule,
      P.price_bit _ (S.emit q b) _ (by omega)]
    change _ ≤ (P.pay i b - P.pay o (S.emit q b)) +
      (product S P).total (some (S.step q b, P.step i b, P.step o (S.emit q b))) w + _
    linarith

/-- A price inequality on actual finite inputs bounds *every* unended
path from below. No assumption about the amount of width loss. -/
theorem prefix_bound (hc : S.FlushBound c) (h : P.Bounded W)
    (mono : ∀ x, P.value (S.tick x) ≤ P.value x) (w : List Bit) :
    -(((c:ℝ)+6)*W) ≤ (product S P).total none w := by
  have hw := h.nonneg
  cases w with
  | nil => rw [Graph.total]; exact neg_nonpos.mpr (by positivity)
  | cons b w =>
    obtain ⟨x,hx,_,le⟩ := complete_path hc h (S.step S.start b) (P.step P.start b) P.start w
    have ht := mono (2*x+b.val)
    rw [S.tick_bit, Reader.value, Reader.value, P.price_bit _ b x (by omega)] at ht
    change _ ≤ P.pay P.start b +
      (product S P).total (some (S.step S.start b, P.step P.start b, P.start)) w
    linarith

end
end SmallMachineConservation
