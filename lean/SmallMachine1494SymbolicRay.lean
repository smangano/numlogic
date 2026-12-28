import SmallMachine1494SymbolicDiagonal
import SmallMachine1494SymbolicSeparation
import SmallMachine1494SymbolicExact

/-!
# Compactness of the deterministic record test for 1494

Kőnig's infinity lemma (1927, Lemma A, pp. 121–122, and the coloring
application on p. 124) applies to finite first-arrival words together
with the colors at their cuts. We diagonalize the labels and colors
simultaneously. A bound on record gaps ensures that no required arrival
escapes to infinity when passing to the limit.

The resulting path uses a single transition function. Each crossed
word must lift at every finite depth, with free boundary bits. No
common preimage across different splices is assumed.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift SmallMachine1494Free

variable {D r : Nat} {u w : List Tag}

/-- There are n crossings left. The first can spend f ticks and the
others D each. At termination the row occupies the required width. -/
private theorem walk_bounds {x j n f : Nat}
    (p : Walk D (2^(j+n)) x (2^(j+1)) f u)
    (small : x < 2^(j+1)) (fuel : f ≤ D) (done : n = 0 → 2^j ≤ x ∧ f = D) :
    n ≤ u.length ∧ u.length + (D-f) ≤ n*D ∧
      ∃ y, Path x u y ∧ 2^(j+n) ≤ y ∧ y < 2^(j+n+1) := by
  induction u generalizing x j n f with
  | nil =>
    rw [Walk] at p
    have z : n = 0 := by
      apply Classical.byContradiction
      intro h
      exact Nat.not_le_of_lt p (Nat.pow_le_pow_right (by decide) (by omega))
    subst n
    obtain ⟨lo,rfl⟩ := done rfl
    exact ⟨by simp, by simp, x, rfl, lo, small⟩
  | cons t u ih =>
    rw [Walk] at p
    obtain ⟨parityOK,active,pos,tail⟩ := p
    cases n with
    | zero => exact False.elim (Nat.not_le_of_lt
        (Nat.pow_lt_pow_right (by decide) (by omega)) active)
    | succ n =>
      let y := g (state (choice t)) x
      have first : Path x [t] y := ⟨parityOK,rfl⟩
      rw [List.length_cons, Nat.succ_mul]
      by_cases hit : 2^(j+1) ≤ y
      · rw [if_pos hit, if_pos hit, ← Nat.pow_succ',
          show j + n.succ = j+1+n by omega] at tail
        have hi : y < 2^(j+1+1) := first.width_bound small
        obtain ⟨lo,bd,z,path,a,b⟩ := ih tail hi (Nat.le_refl _) (fun _ => ⟨hit,rfl⟩)
        rw [show j + n.succ = j+1+n by omega]
        exact ⟨by omega, by omega, z, ⟨parityOK,path⟩, a, b⟩
      · rw [if_neg hit, if_neg hit] at tail
        obtain ⟨lo,bd,z,path,a,b⟩ := ih tail (Nat.lt_of_not_ge hit) (by omega) (by omega)
        rw [Nat.succ_mul] at bd
        exact ⟨by omega, by omega, z, ⟨parityOK,path⟩, a, b⟩

theorem Walk.arrival {k : Nat} (p : Walk D (2^k) 1 2 D u) :
    k ≤ u.length ∧ u.length ≤ k*D ∧
      ∃ y, Path 0 (1 :: u) y ∧ 2^k ≤ y ∧ y < 2^(k+1) := by
  have h := walk_bounds (j := 0) (n := k) (x := 1) (u := u) (D := D) (f := D)
    (by simpa using p) (by decide) (Nat.le_refl _) (fun _ => ⟨by decide,rfl⟩)
  simp only [Nat.zero_add, Nat.sub_self, Nat.add_zero] at h
  obtain ⟨a,b,y,q,c,d⟩ := h
  exact ⟨a,b,y,(Path.append_iff (u := [1]) (v := u)).mpr ⟨1,by rw [Path,Path]; decide +kernel,q⟩,c,d⟩

/-- Agreement with a *single* infinite word, starting at position zero. -/
def Reads (a : Nat → Tag) (w : List Tag) : Prop :=
  ∀ i (hi : i < w.length), w[i] = a i

theorem Reads.prefix_of {a : Nat → Tag} (left : Reads a u) (right : Reads a w)
    (le : u.length ≤ w.length) : u <+: w := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (List.length_take_of_le le).symm
  intro i h _
  rw [List.getElem_take, left i h, right]

/-- The first label is the departure 0 → 1. The remaining labels stay
positive and hit each power of two on time. The splice test concerns
every prefix, including prefixes ending between successive records. -/
structure RecordRay (D r : Nat) where
  tag : Nat → Tag
  color : Nat → Fin r
  step : Fin r → Tag → Fin r
  next : ∀ i, color (i+1) = step (color i) (tag i)
  records : ∀ k : Nat, ∃ u, Walk D (2^k) 1 2 D u ∧ StaysPositive 1 u ∧ Reads tag (1 :: u)
  splice : ∀ {w}, Reads tag w → ∀ i j, i ≤ w.length → j ≤ w.length →
    color i = color j → ∀ d, LiftDepth d (w.take i ++ w.drop j)

theorem RecordRay.colors (p : RecordRay D r) (h : Reads p.tag w) (k : Nat) :
    DeterministicColors w k r := by
  refine ⟨p.color, ?_, fun i j hi hj same => p.splice h i j hi hj same k⟩
  intro i j hi hj same lab
  rw [h i hi, h j hj] at lab
  rw [p.next i, p.next j, same, lab]

theorem RecordRay.not_separated (p : RecordRay D r) (k : Nat) : ¬ Separated D k r := by
  obtain ⟨_,walk,_,read⟩ := p.records k
  exact fun sep => sep walk (p.colors read k)

private theorem positive_prefix {v : List Tag} {x : Nat} (h : StaysPositive x (u ++ v)) :
    StaysPositive x u := by
  induction u generalizing x with
  | nil => trivial
  | cons t u ih => exact ⟨h.1,ih h.2⟩

/-- Fix one concrete finite witness at a time. Its colors beyond the
last cut are ignored, as in DeterministicColors. -/
private structure Sample (D r k : Nat) where
  tail : List Tag
  c : Nat → Fin r
  walk : Walk D (2^k) 1 2 D tail
  positive : StaysPositive 1 tail
  rule : SuccessorRule (1 :: tail) c
  crossing : ∀ i j, i ≤ (1 :: tail).length → j ≤ (1 :: tail).length →
    c i = c j → LiftDepth k ((1 :: tail).take i ++ (1 :: tail).drop j)

private theorem sample_exists {k : Nat} (h : ¬ Separated D k r) : Nonempty (Sample D r k) := by
  apply Classical.byContradiction
  intro none
  apply h
  apply Separated.of_positive
  rintro v walk pos ⟨c,rule,splice⟩
  exact none ⟨⟨v,c,walk,pos,rule,splice⟩⟩

private theorem full_step {a : Nat → Tag} {c : Nat → Fin r}
    (consistent : ∀ i j, c i = c j → a i = a j → c (i+1) = c (j+1)) :
    ∃ δ : Fin r → Tag → Fin r, ∀ i, c (i+1) = δ (c i) (a i) := by
  classical
  let seen (q : Fin r) (t : Tag) (i : Nat) := c i = q ∧ a i = t
  let δ (q : Fin r) (t : Tag) :=
    if h : ∃ i, seen q t i then c (h.choose+1) else q
  refine ⟨δ, fun i => ?_⟩
  have h : ∃ j, seen (c i) (a i) j := ⟨i,rfl,rfl⟩
  rw [show δ (c i) (a i) = c (h.choose+1) by exact dif_pos h]
  exact consistent _ _ h.choose_spec.1.symm h.choose_spec.2.symm

/-- The deadline is fixed as k varies. Witnesses at different k may
initially be unrelated, even having different transition tables. -/
theorem recordRay_iff :
    Nonempty (RecordRay D r) ↔ ∀ k, ¬ Separated D k r := by
  constructor
  · rintro ⟨p⟩
    exact p.not_separated
  intro survive
  let s (k : Nat) := Classical.choice (sample_exists (survive k))
  let w (k : Nat) := 1 :: (s k).tail
  obtain ⟨a,c,limit⟩ := finite_diagonal (fun k i => (w k)[i]?.getD 0) (fun k => (s k).c)
  have matchAt (L N : Nat) : ∃ k ≥ N, L ≤ (w k).length ∧
      (∀ i (hi : i < (w k).length), i < L → (w k)[i] = a i) ∧
      (∀ i ≤ L, (s k).c i = c i) := by
    obtain ⟨k,large,eq⟩ := limit (L+1) (max L N)
    have size : k ≤ (w k).length := Nat.le_succ_of_le (s k).walk.arrival.1
    refine ⟨k,by omega,by omega,?_,fun i hi => (eq i (by omega)).2⟩
    intro i hi lt
    have e := (eq i (by omega)).1
    rwa [List.getElem?_eq_getElem hi, Option.getD_some] at e
  obtain ⟨δ,next⟩ := full_step (a := a) (c := c) (by
    intro i j same lab
    obtain ⟨k,_,len,tag,col⟩ := matchAt (i+j+1) 0
    rw [← col (i+1) (by omega), ← col (j+1) (by omega)]
    apply (s k).rule i j (show i < (w k).length by omega) (show j < (w k).length by omega)
    · rw [col i (by omega), col j (by omega), same]
    · exact (tag i (by omega) (by omega)).trans (lab.trans (tag j (by omega) (by omega)).symm))
  refine ⟨⟨a,c,δ,next,?_,?_⟩⟩
  · intro m
    obtain ⟨k,le,_,tag,_⟩ := matchAt (m*D+1) m
    obtain ⟨u,v,split,walk⟩ := (s k).walk.truncate (Nat.le_refl D)
      (Nat.pow_le_pow_right (by decide) le) (Nat.le_refl D)
    have pos := (s k).positive
    rw [split] at pos
    refine ⟨u,walk,positive_prefix pos,?_⟩
    have e : w k = (1 :: u) ++ v := by simp [w,split]
    rw [e] at tag
    intro i hi
    have bd := walk.arrival.2.1
    have h := tag i (by rw [List.length_append]; omega)
      (by rw [List.length_cons] at hi; omega)
    rwa [List.getElem_append_left hi] at h
  · intro u read i j hi hj same d
    obtain ⟨k,deep,len,tag,col⟩ := matchAt u.length d
    have eq : u = (w k).take u.length := by
      apply List.ext_getElem (List.length_take_of_le len).symm
      intro b hb _
      rw [List.getElem_take, read b hb, tag b _ hb]
    obtain ⟨v,split⟩ := List.prefix_iff_eq_take.mpr eq
    have paint : (s k).c i = (s k).c j := by rw [col i hi, col j hj, same]
    have lift : LiftDepth d ((w k).take i ++ (w k).drop j) :=
      ((s k).crossing i j (Nat.le_trans hi len) (Nat.le_trans hj len) paint).of_le deep
    rw [← split, List.take_append_of_le_length hi, List.drop_append_of_le_length hj,
      ← List.append_assoc] at lift
    exact lift.segment ⟨[],v,rfl⟩

/-- A full reader supplies a single infinite path, even though its finite
tests may use different words and different accepting contexts. -/
theorem Recognizer.recordRay {m M : Nat} (A : Recognizer m) (c : Certificate A.accepts)
    (small : m ≤ M) (pos : 2 ≤ M) : Nonempty (RecordRay (3*M/2-2) (M-1)) := by
  apply recordRay_iff.mpr
  intro k sep
  obtain ⟨_,walk,_,_,colors⟩ := A.spaced_deterministic c small pos k
  exact sep walk colors

/-- The exact target of the single-path method. Any fixed pair (D,r)
would defeat this method at all sufficiently large state budgets.
The converse from a ray to a full reader is *not* asserted. -/
theorem no_rays_iff_separations :
    (∀ D r, ¬ Nonempty (RecordRay D r)) ↔
    (∀ B : Nat, ∃ M k : Nat, B ≤ M ∧ Separated (3*M/2-2) k (M-1)) := by
  constructor
  · intro absent B
    have stop : ¬ ∀ k, ¬ Separated (3*B/2-2) k (B-1) :=
      fun all => absent _ _ (recordRay_iff.mpr all)
    obtain ⟨k,h⟩ := Classical.not_forall.mp stop
    refine ⟨B,k,Nat.le_refl _,?_⟩
    intro u walk colors
    exact h (fun fail => fail walk colors)
  · rintro many D r ⟨p⟩
    obtain ⟨M,k,size,sep⟩ := many (D+r+2)
    exact p.not_separated k (sep.mono (by omega) (Nat.le_refl _) (by omega))

theorem unbounded_of_no_rays (absent : ∀ D r, ¬ Nonempty (RecordRay D r)) :
    ∀ B : Nat, ∃ n : Nat, ∀ m ≤ B, ∀ A : Recognizer m, ¬ A.Tests n :=
  unbounded_of_separations (no_rays_iff_separations.mp absent)

end SmallMachine1494Symbolic
