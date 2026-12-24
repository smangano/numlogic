import SmallMachineConservationCycles

/-!
# Claude's climbing-pair criterion (board, 24 December 2026, 14:35 UTC, B)

On a forward-closed set of reader states the graph equations may force the
payment to be a constant plus a difference of potentials. One common low
prefix into that set suffices. Other inputs need never enter it.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit low)
open SmallMachineRegular (width)
noncomputable section

/-- Put a low-first list of bits in front of a canonical high word. -/
def prepend : List Bit → ℕ → ℕ
  | [], x => x
  | b :: u, x => 2 * prepend u x + b.val

/-- All listed bits really occur. The high word may be empty, but the
common prefix must then itself be canonical. -/
def Unpadded : List Bit → ℕ → Prop
  | [], _ => True
  | b :: u, x => 0 < 2 * prepend u x + b.val ∧ Unpadded u x

theorem unpadded_of_pos (u : List Bit) {x : ℕ} (hx : 0 < x) : Unpadded u x := by
  suffices 0 < prepend u x ∧ Unpadded u x from this.2
  induction u with
  | nil => exact ⟨hx, trivial⟩
  | cons b u ih =>
    have pos : 0 < 2 * prepend u x + b.val := by omega
    exact ⟨pos, pos, ih.2⟩

theorem width_prepend (u : List Bit) (x : ℕ) (h : Unpadded u x) :
    width (prepend u x) = u.length + width x := by
  induction u with
  | nil => simp [prepend]
  | cons b u ih =>
    rw [Unpadded] at h
    rw [prepend, width, if_neg h.1.ne', show (2 * prepend u x + b.val)/2 = prepend u x by omega,
      ih h.2, List.length_cons]
    omega

variable {Q R : Type}

namespace Reader
variable (P : Reader R)

def advance (r : R) : List Bit → R
  | [] => r
  | b :: u => advance (P.step r b) u

def charges (r : R) : List Bit → ℝ
  | [] => 0
  | b :: u => P.pay r b + charges (P.step r b) u

def endState (r : R) (x : ℕ) : R :=
  if x = 0 then r else endState (P.step r (low x)) (x/2)
termination_by x
decreasing_by omega

theorem price_prepend (r : R) (u : List Bit) (x : ℕ) (h : Unpadded u x) :
    P.price r (prepend u x) = P.charges r u + P.price (P.advance r u) x := by
  induction u generalizing r with
  | nil => simp [prepend, charges, advance]
  | cons b u ih =>
    rw [Unpadded] at h
    rw [prepend, P.price_bit _ _ _ h.1, ih _ h.2, charges, advance, add_assoc]

/-- Once inside B, both possible next bits keep the reader there. -/
def Stable (B : R → Prop) : Prop := ∀ r, B r → ∀ b, B (P.step r b)

/-- The form of the payments to be deduced from the graph equations. -/
def LinearOn (B : R → Prop) (a : ℝ) (ψ : R → ℝ) : Prop :=
  ∀ r, B r → ∀ b, P.pay r b = a + ψ (P.step r b) - ψ r

/-- Width is bounded above by the price plus one uniform constant. -/
def CoversWidth : Prop := ∃ H : ℝ, ∀ x, (width x : ℝ) ≤ P.value x + H

variable {B : R → Prop} {a : ℝ} {ψ : R → ℝ}

/-- The potentials cancel at every interior cell. The end charge is arbitrary. -/
theorem telescope (closed : P.Stable B) (hl : P.LinearOn B a ψ)
    (r : R) (hr : B r) (x : ℕ) :
    P.price r x = a * (width x : ℝ) + ψ (P.endState r x) - ψ r + P.finish (P.endState r x) := by
  induction x using Nat.strongRecOn generalizing r with
  | ind x ih =>
    rw [price, endState, width]
    split
    · simp
    · rw [hl r hr, ih (x/2) (by omega) _ (closed r hr (low x))]
      push_cast
      ring

/-- Appending an arbitrarily high one to the *same* low prefix forces
slope at least one. No bound on entry times of other words is needed. -/
theorem slope_ge_one [Finite R] (closed : P.Stable B) (hl : P.LinearOn B a ψ)
    (u : List Bit) (hu : B (P.advance P.start u)) (cover : P.CoversWidth) : 1 ≤ a := by
  classical
  letI := Fintype.ofFinite R
  obtain ⟨H,hH⟩ := cover
  let f (r : R) := ψ r + P.finish r
  have h : (Finset.univ : Finset R).Nonempty := ⟨P.start, Finset.mem_univ _⟩
  obtain ⟨r,_,hmax⟩ := Finset.univ.exists_max_image f h
  by_contra! ha
  have pos : 0 < 1-a := sub_pos.mpr ha
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((P.charges P.start u + f r - ψ (P.advance P.start u) + H) / (1-a))
  have big := (div_lt_iff₀ pos).mp hn
  have wide : n < width (2^n) := lt_of_not_ge (by rw [width_le_iff]; exact lt_irrefl _)
  have grow := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr wide) pos
  have full := unpadded_of_pos u (x := 2^n) (by positivity)
  have bound := hH (prepend u (2^n))
  rw [width_prepend u _ full, Nat.cast_add, value, price_prepend _ _ _ _ full,
    P.telescope closed hl _ hu] at bound
  have top := hmax (P.endState (P.advance P.start u) (2^n)) (Finset.mem_univ _)
  unfold f at top big
  linarith only [bound, top, big, grow, Nat.cast_nonneg (α := ℝ) u.length]

/-- Exact price change. The two end charges cancel even if the end
state is different from the state just after the common prefix. -/
theorem price_difference (closed : P.Stable B) (hl : P.LinearOn B a ψ)
    (u : List Bit) (hu : B (P.advance P.start u))
    (x y : ℕ) (hx : Unpadded u x) (hy : Unpadded u y)
    (he : P.endState (P.advance P.start u) x = P.endState (P.advance P.start u) y) :
    P.value (prepend u y) - P.value (prepend u x) =
      a * ((width (prepend u y) : ℝ) - width (prepend u x)) := by
  rw [value, value, P.price_prepend _ _ _ hy, P.price_prepend _ _ _ hx,
    P.telescope closed hl _ hu y, P.telescope closed hl _ hu x, he,
    width_prepend _ _ hy, width_prepend _ _ hx]
  push_cast
  ring

end Reader

/-- The inequality part of S2 on all reachable edges. -/
def EdgeIneq (S : Scanner Q) (P : Reader R) (φ : Vertex Q R → ℝ) : Prop :=
  ∀ p, Reachable S P p → ∀ b,
    φ p ≤ (product S P).cost p b + φ ((product S P).step p b)

/-- The graph constraints must force the linear form on both keys
of every state in B. A condition on only the closed edges suffices. -/
def ForcesLinear (S : Scanner Q) (P : Reader R) (B : R → Prop) : Prop :=
  ∀ φ : Vertex Q R → ℝ, EdgeIneq S P φ →
    (∀ p, Reachable S P p → ClosedAt S P p → ∀ b,
      φ p = (product S P).cost p b + φ ((product S P).step p b)) →
    ∃ a ψ, P.LinearOn B a ψ

/-- The same low prefix takes both words into B. Reading the remaining
high words then leads to the same final state. The wider word occurs
later on the orbit of the narrower one. -/
def ClimbingPair (S : Scanner Q) (P : Reader R) (B : R → Prop) : Prop :=
  ∃ (u : List Bit) (x y t : ℕ), Unpadded u x ∧ Unpadded u y ∧ B (P.advance P.start u) ∧
    P.endState (P.advance P.start u) x = P.endState (P.advance P.start u) y ∧
    width (prepend u x) < width (prepend u y) ∧ S.tick^[t] (prepend u x) = prepend u y

/-- Claude's exclusion criterion. Neither a uniform entry time nor a
bound on the width gain of other orbits is necessary. -/
theorem no_price_of_climb [Finite Q] [Finite R] (S : Scanner Q) (P : Reader R)
    {B : R → Prop} (closed : P.Stable B) (force : ForcesLinear S P B)
    (pair : ClimbingPair S P B) :
    ¬ ((∀ x, P.value (S.tick x) ≤ P.value x) ∧ P.CoversWidth) := by
  rintro ⟨mono, cover⟩
  obtain ⟨a,ψ,hl⟩ := force (product S P).potential
    (fun p hr b => (S2_edges S P mono p hr b).1)
    (fun p hr hc b => (S2_edges S P mono p hr b).2 hc)
  obtain ⟨u,x,y,t,hx,hy,hu,he,gain,orbit⟩ := pair
  have ha := P.slope_ge_one closed hl u hu cover
  have diff := P.price_difference closed hl u hu x y hx hy he
  have larger : 0 < P.value (prepend u y) - P.value (prepend u x) := by
    rw [diff]
    exact mul_pos (lt_of_lt_of_le zero_lt_one ha) (sub_pos.mpr (Nat.cast_lt.mpr gain))
  have down (z n : ℕ) : P.value (S.tick^[n] z) ≤ P.value z := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (mono _).trans ih
  have smaller := down (prepend u x) t
  rw [orbit] at smaller
  exact (not_lt_of_ge smaller) (sub_pos.mp larger)

end
end SmallMachineConservation
