import SmallMachineConservationProduct

/-!
# S2 on finite scanners and readers

The graph hypotheses are consequences of the actual price inequality on
natural numbers. We do not assume that a certificate generator has found
credits, that widths stay close, or that an orbit samples words uniformly.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit)
noncomputable section

variable {Q R : Type} (S : Scanner Q) (P : Reader R)

theorem Reader.exists_bound [Finite R] (P : Reader R) : ∃ W, P.Bounded W := by
  classical
  letI := Fintype.ofFinite R
  let f (p : R × Bit) := max |P.pay p.1 p.2| |P.finish p.1|
  have h : (Finset.univ : Finset (R × Bit)).Nonempty := ⟨(P.start,0), Finset.mem_univ _⟩
  obtain ⟨p,_,hp⟩ := Finset.univ.exists_max_image f h
  refine ⟨f p, fun r b => ?_, fun r => ?_⟩
  · exact (le_max_left _ _).trans (hp (r,b) (Finset.mem_univ _))
  · exact (le_max_right _ _).trans (hp (r,0) (Finset.mem_univ _))

theorem Scanner.exists_flush [Finite Q] (S : Scanner Q) : ∃ c, S.FlushBound c := by
  classical
  letI := Fintype.ofFinite Q
  have h : (Finset.univ : Finset Q).Nonempty := ⟨S.start, Finset.mem_univ _⟩
  obtain ⟨q,_,hq⟩ := Finset.univ.exists_max_image (fun q => S.scan q 0) h
  exact ⟨S.scan q 0, fun r => lt_of_le_of_lt (hq r (Finset.mem_univ _)) Nat.lt_two_pow_self⟩

/-- Reachable from the distinguished root, with the dropped bit included. -/
def Reachable (p : Vertex Q R) : Prop := ∃ u, (product S P).walk none u = p

/-- Every continuation can be followed by a path back to p. This is
equivalent to the strongly connected component of p having no exit. -/
def ClosedAt (p : Vertex Q R) : Prop :=
  ∀ u, ∃ v, (product S P).walk ((product S P).walk p u) v = p

variable [Finite Q] [Finite R]

private theorem finite_vertex : Finite (Vertex Q R) := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite R
  unfold Vertex
  infer_instance

private theorem graph_bounds (mono : ∀ x, P.value (S.tick x) ≤ P.value x) :
    ∃ K, (∀ w, -K ≤ (product S P).total none w) ∧ (∀ n, (product S P).mean none n ≤ K) := by
  obtain ⟨W,hw⟩ := P.exists_bound
  obtain ⟨c,hc⟩ := S.exists_flush
  refine ⟨((c:ℝ)+6)*W, prefix_bound hc hw mono, ?_⟩
  have pos := hw.nonneg
  intro n
  cases n with
  | zero => rw [Graph.mean]; positivity
  | succ n =>
    rw [root_mean]
    refine (abs_le.mp (hw.avg_step P.start n)).2.trans ?_
    linarith [show 0 ≤ (c:ℝ)*W by positivity]

/-- S2(i). Even a reachable cycle in a component with exits cannot
have negative input-minus-output cost. -/
theorem S2_nonneg (mono : ∀ x, P.value (S.tick x) ≤ P.value x)
    (p : Vertex Q R) (hr : Reachable S P p)
    (w : List Bit) (hw : (product S P).walk p w = p) :
    0 ≤ (product S P).total p w := by
  obtain ⟨K,hb,_⟩ := graph_bounds S P mono
  exact (product S P).nonneg_cycle none K hb p hr w hw

/-- One potential makes every reachable edge nonnegative and every
reachable edge in a closed component tight. -/
theorem S2_edges (mono : ∀ x, P.value (S.tick x) ≤ P.value x)
    (p : Vertex Q R) (hr : Reachable S P p) (b : Bit) :
    let G := product S P
    G.potential p ≤ G.cost p b + G.potential (G.step p b) ∧
    (ClosedAt S P p → G.potential p = G.cost p b + G.potential (G.step p b)) := by
  letI : Finite (Vertex Q R) := finite_vertex
  obtain ⟨K,hb,hm⟩ := graph_bounds S P mono
  exact ⟨(product S P).potential_le none K hb p hr b,
    fun hc => (product S P).potential_eq none K hb hm p hr hc b⟩

/-- S2. On a reachable closed component, the input and output
charges along every cycle are equal. -/
theorem S2 (mono : ∀ x, P.value (S.tick x) ≤ P.value x)
    (p : Vertex Q R) (hr : Reachable S P p) (hc : ClosedAt S P p)
    (w : List Bit) (hw : (product S P).walk p w = p) :
    (product S P).total p w = 0 := by
  letI : Finite (Vertex Q R) := finite_vertex
  obtain ⟨K,hb,hm⟩ := graph_bounds S P mono
  exact (product S P).conserve none K hb hm p hr hc w hw

/-- Reversing all charges keeps the same product transitions. -/
def Reader.neg (P : Reader R) : Reader R :=
  { P with pay := fun r b => -P.pay r b, finish := fun r => -P.finish r }

omit [Finite Q] [Finite R] in
private theorem neg_price (r : R) (x : ℕ) : P.neg.price r x = -P.price r x := by
  induction x using Nat.strongRecOn generalizing r with
  | ind x ih =>
    conv_lhs => rw [Reader.price]
    conv_rhs => rw [Reader.price]
    split
    · rfl
    · rw [ih (x/2) (by omega)]
      change -P.pay r _ + -P.price (P.step r _) _ = _
      ring

omit [Finite Q] [Finite R] in
private theorem neg_walk (p : Vertex Q R) (w : List Bit) :
    (product S P.neg).walk p w = (product S P).walk p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    rw [Graph.walk, Graph.walk, ih]
    rfl

omit [Finite Q] [Finite R] in
private theorem neg_total (p : Vertex Q R) (w : List Bit) :
    (product S P.neg).total p w = -(product S P).total p w := by
  induction w generalizing p with
  | nil => simp [Graph.total]
  | cons b w ih =>
    rw [Graph.total, Graph.total, ih]
    have e : (product S P.neg).cost p b = -(product S P).cost p b := by
      rcases p with _ | ⟨q,i,o⟩
      · rfl
      · change -P.pay i b - -P.pay o (S.emit q b) = -(P.pay i b - P.pay o (S.emit q b))
        ring
    rw [e, ← neg_add]
    rfl

/-- The same conservation law for scores that can only increase. -/
theorem S2_rising (mono : ∀ x, P.value x ≤ P.value (S.tick x))
    (p : Vertex Q R) (hr : Reachable S P p) (hc : ClosedAt S P p)
    (w : List Bit) (hw : (product S P).walk p w = p) :
    (product S P).total p w = 0 := by
  have m : ∀ x, P.neg.value (S.tick x) ≤ P.neg.value x := by
    intro x
    simp only [Reader.value, neg_price, neg_le_neg_iff]
    exact mono x
  rw [← neg_eq_zero, ← neg_total]
  apply S2 S P.neg m p _ _ w
  · rwa [neg_walk]
  · simpa only [Reachable, neg_walk] using hr
  · simpa only [ClosedAt, neg_walk] using hc
end
end SmallMachineConservation
