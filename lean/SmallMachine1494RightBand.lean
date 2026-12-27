import SmallMachine1494RightPhase

/-!
# A fixed interval and a periodic height profile

Claude's quadratic bounds (board, 26 December 2026, 22:16 and 22:23 UTC).
The induction removes the last interior tick and raises the base of
the strip. It never assumes that the flips on any single row fill an
interval, or that their count increases downwards.
-/

namespace SmallMachine1494RightWall

variable {a b : Track} {d k n H : Nat}

/-- The two tracks agree at t from row d upwards, including d. -/
def Above (a b : Track) (t d : Nat) : Prop := ∀ i, d ≤ i → a t i = b t i

private def liftBase (a : Track) (d : Nat) : Track := fun t i => a t (d+i)

private theorem lift_run (r : Strip a n) (d : Nat) : Strip (liftBase a d) n := by
  intro t ht i
  simp only [liftBase, ← Nat.add_assoc]
  exact r t ht (d+i)

private theorem lift_eq {t : Nat} (e : Above a b t d) :
    liftBase a d t = liftBase b d t :=
  funext fun i => e _ (by omega)

/-- If the flanks agree above a common cut, the rightmost interior
tick agrees after raising that cut by 2k+5 rows. -/
theorem peel (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (left : Above a b 0 d) (right : Above a b (k+1) d) :
    Above a b k (d+(2*k+5)) := by
  intro i hi
  apply Decidable.byContradiction
  intro diff
  have ne : liftBase a d k (i-d) ≠ liftBase b d k (i-d) := by
    unfold liftBase
    rw [show d+(i-d) = i by omega]
    exact diff
  have h := two_flanks (lift_run ra d) (lift_run rb d) (lift_eq left) (lift_eq right) ne
  omega

private theorem budget_succ (k : Nat) :
    (k+1)^2 + 6*(k+1) = (2*(k+1)+5) + (k^2 + 6*k) := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The two boundary ticks may carry different bit strings. Each
must agree with its own counterpart from the base d upwards. -/
theorem fixed_interval (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (left : Above a b 0 d) (right : Above a b (k+1) d) :
    ∀ t ≤ k, Above a b t (d + (k^2 + 6*k)) := by
  induction k generalizing d with
  | zero =>
    intro t ht
    rw [show t = 0 by omega]
    simpa using left
  | succ k ih =>
    have edge := peel ra rb left right
    intro t ht i hi
    rw [budget_succ, ← Nat.add_assoc] at hi
    by_cases last : t = k+1
    · subst t
      exact edge i (by omega)
    · exact ih (fun u hu => ra u (by omega)) (fun u hu => rb u (by omega))
        (fun j hj => left j (by omega)) edge t (by omega) i hi

/-- An interior difference at H ≥ d leaves strictly fewer than k²+6k
further rows down to the fixed base d. -/
theorem no_standstill (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (left : Above a b 0 d) (right : Above a b (k+1) d)
    {t : Nat} (ht : t ≤ k) (diff : a t H ≠ b t H) :
    H < d + (k^2 + 6*k) :=
  Nat.lt_of_not_ge fun hi => diff (fixed_interval ra rb left right t ht H hi)

/-- If both outside ticks still agree from the birth height upwards,
one of them must differ within the next k²+6k rows down, provided
that many rows exist. No assumptions on the interior gaps are needed. -/
theorem escape_below (ra : Strip a (k+1)) (rb : Strip b (k+1))
    (left : Above a b 0 H) (right : Above a b (k+1) H)
    (room : k^2 + 6*k ≤ H) {t : Nat} (ht : t ≤ k) (diff : a t H ≠ b t H) :
    ∃ j, H - (k^2 + 6*k) ≤ j ∧ j < H ∧
      (a 0 j ≠ b 0 j ∨ a (k+1) j ≠ b (k+1) j) := by
  apply Classical.byContradiction
  intro no
  have l : Above a b 0 (H - (k^2 + 6*k)) := by
    intro j hj
    by_cases low : j < H
    · exact Decidable.byContradiction fun ne => no ⟨j,hj,low,Or.inl ne⟩
    · exact left _ (by omega)
  have r : Above a b (k+1) (H - (k^2 + 6*k)) := by
    intro j hj
    by_cases low : j < H
    · exact Decidable.byContradiction fun ne => no ⟨j,hj,low,Or.inr ne⟩
    · exact right _ (by omega)
  have bound := no_standstill ra rb l r ht diff
  omega

/-- A complete time evolution. This only constrains the local bit rule. -/
def Evolves (a : Track) : Prop := ∀ t, Back (a t) (a (t+1))

/-- Each tick has a highest differing bit. -/
def Peaks (a b : Track) (h : Nat → Nat) : Prop :=
  ∀ t, a t (h t) ≠ b t (h t) ∧ ∀ j, h t < j → a t j = b t j

private def fromTick (a : Track) (u : Nat) : Track := fun t => a (u+t)

private theorem run_from (e : Evolves a) (u n : Nat) : Strip (fromTick a u) n :=
  fun t _ => e (u+t)

variable {h : Nat → Nat} {g : Nat}

/-- A downward jump forces common ones in the next tick at every
position from h(t+1)+1 through h(t)−2, inclusive. -/
theorem profile_ones (ea : Evolves a) (eb : Evolves b) (peak : Peaks a b h)
    (t i : Nat) (lo : h (t+1) < i) (hi : i+2 ≤ h t) :
    a (t+1) i = true ∧ b (t+1) i = true := by
  let d := h (t+1)+1
  have eq : liftBase a d (t+1) = liftBase b d (t+1) :=
    funext fun j => (peak (t+1)).2 _ (by unfold d; omega)
  have l := lift_run (show Strip a (t+1) from fun u _ => ea u) d t (by omega)
  have r := lift_run (show Strip b (t+1) from fun u _ => eb u) d t (by omega)
  rw [eq] at l
  have ne : liftBase a d t (h t-d) ≠ liftBase b d t (h t-d) := by
    unfold liftBase
    rw [show d+(h t-d) = h t by unfold d; omega]
    exact (peak t).1
  have one := ones l r ne (i-d) (by unfold d; omega)
  unfold liftBase at one
  rw [show d+(i-d) = i by unfold d; omega] at one
  exact ⟨((peak (t+1)).2 i lo).trans one,one⟩

/-- Both flanks have height at most m. Taking m to be
the right flank's peak gives Claude's individual drop estimate. -/
theorem drop (ea : Evolves a) (eb : Evolves b) (peak : Peaks a b h) {u m : Nat}
    (lo : h u ≤ m) (hi : h (u+k+1) ≤ m) :
    h (u+k) ≤ m + (2*k+5) := by
  have l : Above (fromTick a u) (fromTick b u) 0 (m+1) :=
    fun i j => (peak u).2 i (by omega)
  have r : Above (fromTick a u) (fromTick b u) (k+1) (m+1) :=
    fun i j => (peak (u+k+1)).2 i (by omega)
  have edge := peel (run_from ea u _) (run_from eb u _) l r
  have bound : h (u+k) < (m+1)+(2*k+5) :=
    Nat.lt_of_not_ge fun j => (peak (u+k)).1 (edge _ j)
  omega

private theorem wrap_mod (wrap : ∀ t, h (t+g) = h t) (t : Nat) : h (t%g) = h t := by
  have reps (n : Nat) : h (t%g+g*n) = h (t%g) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, wrap, ih]
  have e := reps (t/g)
  rw [Nat.mod_add_div] at e
  exact e.symm

/-- Bound every ordered pair of profile heights. Only the profile has
to repeat at g. The two tracks may exchange roles after a lap. -/
theorem lap (ea : Evolves a) (eb : Evolves b) (peak : Peaks a b h)
    (pos : 0 < g) (wrap : ∀ t, h (t+g) = h t) (s t : Nat) :
    h s ≤ h t + (g-1)*(g+5) := by
  obtain ⟨k,rfl⟩ : ∃ k, g = k+1 := ⟨g-1,by omega⟩
  let i := (s%(k+1)+(k+1)-t%(k+1))%(k+1)
  have hi : i ≤ k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have same : h (t+i) = h s := by
    rw [← wrap_mod wrap (t+i), ← wrap_mod wrap s]
    congr 1
    unfold i
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    have lt := Nat.mod_lt t (show 0 < k+1 by omega)
    rw [show t%(k+1)+(s%(k+1)+(k+1)-t%(k+1)) = s%(k+1)+(k+1) by omega,
      Nat.add_mod_right, Nat.mod_mod]
  have l : Above (fromTick a t) (fromTick b t) 0 (h t+1) :=
    fun j hj => (peak t).2 j hj
  have r : Above (fromTick a t) (fromTick b t) (k+1) (h t+1) :=
    fun j hj => (peak (t+(k+1))).2 j (by rw [wrap]; exact hj)
  have d := no_standstill (run_from ea t _) (run_from eb t _) l r hi (peak (t+i)).1
  rw [same] at d
  rw [Nat.add_sub_cancel, show k+1+5 = k+6 by omega, Nat.mul_add,
    Nat.mul_comm k 6, ← Nat.pow_two]
  omega

end SmallMachine1494RightWall
