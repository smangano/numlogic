import SmallMachineRankHeadReduction
import CollatzProof.Arctic.SupportDfa
import CollatzProof.Arctic.Canon

/-!
# Realizing a one-tape score as an arctic matrix reader

The two summands of the state type carry the score table and the DFA
for the bounded domain. We propagate both backwards. After reading a
high-first word, the vector records the best accepting run from each
possible low-first starting state. Its support in the second summand
records acceptance by the DFA. Only the first summand is read out.

The leading one, suppressed in Nashida's convention, is incorporated
into the initial vector.
-/

namespace SmallMachineRank.Heads

open SmallMachineU.EnvelopeLower SmallMachineRegular Collatz.Arctic Matrix

theorem bits_binTail {x : ℕ} (hx : 0 < x) :
    bits x = ((binTail x).map Collatz.Arctic.toBool).reverse ++ [true] := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases small : x = 1
    · subst x
      decide +kernel
    have pos : 0 < x / 2 := by omega
    have low : bits x = x.testBit 0 :: bits (x / 2) := by
      have len : width x = width (x / 2) + 1 := by rw [width, ite_eq_right (by omega)]
      unfold bits
      rw [len, List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      change x.testBit i.val.succ = _
      rw [Nat.testBit_succ]
    have high : binTail x = binTail (x / 2) ++ [bitL (x % 2)] := by
      have t := binTail_two_mul_add (x / 2) (x % 2) pos (by omega)
      rwa [show 2 * (x/2) + x%2 = x by omega] at t
    have bit : Collatz.Arctic.toBool (bitL (x % 2)) = x.testBit 0 := by
      rw [Nat.testBit_zero]
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [low, ih (x / 2) (by omega) pos, high]
    simp [bit]

theorem width_lenT {x : ℕ} (hx : 0 < x) : width x = lenT x + 1 := by
  rw [← bits_length, bits_binTail hx]
  simp [lenT]

namespace ScoreTable

open Classical

noncomputable section

/-- A table entry is minus infinity for an empty set of scores and
the attained maximum otherwise. -/
private def Best (v : Arc) (P : ℕ → Prop) : Prop :=
  (∀ n, P n → Arc.fin n ≤ v) ∧ (∀ n, v = Arc.fin n → P n)

private lemma finite_iff (v : Arc) : v ≠ 0 ↔ ∃ n, v = Arc.fin n :=
  (Arc.ne_zero_iff_val _).trans (Arc.val_ne_bot_iff _)

private lemma fin_eq {m n : ℕ} (e : Arc.fin m = Arc.fin n) : m = n :=
  le_antisymm (Arc.fin_le_fin.mp e.le) (Arc.fin_le_fin.mp e.ge)

private lemma fin_ne (n : ℕ) : Arc.fin n ≠ 0 := (finite_iff _).mpr ⟨n, rfl⟩

private lemma Best.visible {v : Arc} {P : ℕ → Prop} (h : Best v P) :
    v ≠ 0 ↔ ∃ n, P n := by
  constructor
  · intro hv
    obtain ⟨n, eq⟩ := (finite_iff v).mp hv
    exact ⟨n, h.2 n eq⟩
  · rintro ⟨n, hn⟩ eq
    have le := h.1 n hn
    rw [eq] at le
    exact fin_ne n (le_antisymm le (show (⊥ : Arc) ≤ Arc.fin n from bot_le))

private def chooseWeight (B : ℕ) (P : ℕ → Prop) : Arc :=
  ∑ n ∈ Finset.range (B + 1), if P n then Arc.fin n else 0

private lemma choose_best {B : ℕ} {P : ℕ → Prop} (h : ∀ n, P n → n ≤ B) :
    Best (chooseWeight B P) P := by
  let weight : ℕ → Arc := fun n => if P n then Arc.fin n else 0
  constructor
  · intro n hn
    have mem : n ∈ Finset.range (B+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (h n hn))
    have e : weight n = Arc.fin n := ite_eq_left hn
    exact e.ge.trans (Arc.le_sum_of_mem weight mem)
  · intro n eq
    have nonempty : (Finset.range (B + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨i, _, hit⟩ := Arc.exists_eq_sum nonempty weight
    have he : weight i = Arc.fin n := hit.trans eq
    by_cases hi : P i
    · have en : i = n := fin_eq ((show weight i = Arc.fin i from ite_eq_left hi).symm.trans he)
      exact en ▸ hi
    · exact False.elim (fin_ne n (he.symm.trans (ite_eq_right hi)))

variable {q : ℕ} {Q : Type} (C : Reader q) (step : Q → Bool → Q) (ok : Q → Prop)

private abbrev State (q : ℕ) (Q : Type) := Fin q ⊕ Q

private def Runs : State q Q → Bin → ℕ → Prop
  | .inl s, x, n => Score C s x n
  | .inr d, x, n => n = 0 ∧ ok (x.foldl step d)

private def EdgeWeight : State q Q → Bool → State q Q → ℕ → Prop
  | .inl s, b, .inl t, n => n < 2*q ∧ ∃ y, Path C s [b] y n t
  | .inr d, b, .inr f, n => n = 0 ∧ f = step d b
  | _, _, _, _ => False

private lemma empty_le (s : State q Q) (n : ℕ) (h : Runs C step ok s [] n) : n ≤ q := by
  cases s with
  | inl s =>
    change Score C s [] n at h
    cases h with
    | stop small _ _ => exact Nat.le_of_lt small
  | inr d =>
    change n = 0 ∧ _ at h
    omega

private lemma edge_le (s : State q Q) (b : Bool) (t : State q Q) (n : ℕ)
    (h : EdgeWeight C step s b t n) : n ≤ 2*q := by
  cases s <;> cases t <;> simp only [EdgeWeight] at h <;> omega

private lemma runs_cons (s : State q Q) (b : Bool) (x : Bin) (n : ℕ) :
    Runs C step ok s (b :: x) n ↔
      ∃ t m l, Runs C step ok t x m ∧ EdgeWeight C step s b t l ∧ l+m = n := by
  constructor
  · intro h
    cases s with
    | inl s =>
      change Score C s _ _ at h
      cases h with
      | @read _ u _ _ y w v small edge tail =>
        exact ⟨.inl u,v,w,tail,⟨small,y,edge⟩,rfl⟩
    | inr d =>
      change n = 0 ∧ ok (x.foldl step (step d b)) at h
      exact ⟨.inr (step d b),0,0,⟨rfl,h.2⟩,⟨rfl,rfl⟩,h.1.symm⟩
  · rintro ⟨t,m,l,runs,edge,rfl⟩
    cases s <;> cases t <;> simp only [Runs, EdgeWeight, List.foldl_cons] at * <;> try contradiction
    · obtain ⟨small,y,path⟩ := edge
      exact .read small path runs
    · obtain ⟨rfl,rfl⟩ := edge
      simpa only [zero_add] using runs


variable {D : ℕ} (e : State q Q ≃ Fin D)

/-- The row index is the target of the low-first transition. -/
private def table : Interp D := fun a i j =>
  chooseWeight (2*q) (EdgeWeight C step (e.symm j) (Collatz.Arctic.toBool a) (e.symm i))

private def base : Fin D → Arc := fun j =>
  chooseWeight q (Runs C step ok (e.symm j) [])

private def Valid (v : Fin D → Arc) (x : Bin) :=
  ∀ j, Best (v j) (Runs C step ok (e.symm j) x)

private lemma valid_base : Valid C step ok e (base C step ok e) [] :=
  fun _ => choose_best (empty_le C step ok _)

private lemma valid_letter {v : Fin D → Arc} {x : Bin} (h : Valid C step ok e v x)
    (a : Letter) :
    Valid C step ok e (v ᵥ* table C step e a) (Collatz.Arctic.toBool a :: x) := by
  intro j
  have entry (i : Fin D) : Best (table C step e a i j)
      (EdgeWeight C step (e.symm j) (Collatz.Arctic.toBool a) (e.symm i)) :=
    choose_best (edge_le C step _ _ _)
  let f : Fin D → Arc := fun i => v i * table C step e a i j
  change Best (∑ i, f i) _
  constructor
  · intro n hn
    obtain ⟨t,m,l,rest,edge,rfl⟩ := (runs_cons C step ok _ _ _ _).mp hn
    let i := e t
    have ht : e.symm i = t := e.symm_apply_apply _
    rw [← ht] at rest edge
    rw [Nat.add_comm, ← Arc.fin_mul_fin]
    exact (Arc.mul_le_mul_of_le ((h i).1 m rest) ((entry i).1 l edge)).trans
      (Arc.le_sum_of_mem f (Finset.mem_univ i))
  · intro n eq
    have idx : (Finset.univ : Finset (Fin D)).Nonempty := ⟨j, Finset.mem_univ _⟩
    obtain ⟨i,_,hit⟩ := Arc.exists_eq_sum idx f
    have prod : v i * table C step e a i j = Arc.fin n := hit.trans eq
    have both := (Arc.mul_ne_zero_iff _ _).mp (show v i * table C step e a i j ≠ 0 by
      rw [prod]
      exact fin_ne _)
    obtain ⟨m,hm⟩ := (finite_iff _).mp both.1
    obtain ⟨l,hl⟩ := (finite_iff _).mp both.2
    rw [hm,hl,Arc.fin_mul_fin] at prod
    exact (runs_cons C step ok _ _ _ _).mpr
      ⟨e.symm i,m,l,(h i).2 m hm,(entry i).2 l hl,(Nat.add_comm _ _).trans (fin_eq prod)⟩

private lemma valid_word (w : Word) :
    Valid C step ok e (vecAfter (base C step ok e) (table C step e) w)
      (w.map Collatz.Arctic.toBool).reverse := by
  induction w using List.reverseRecOn with
  | nil =>
    simpa [vecAfter, ev] using valid_base C step ok e
  | append_singleton w a ih =>
    rw [vecAfter_append]
    simpa [vecAfter, ev] using valid_letter C step ok e ih a

private def row : Fin D → Arc := vecAfter (base C step ok e) (table C step e) [Letter.t]

private lemma valid_bits {x : ℕ} (hx : 0 < x) :
    Valid C step ok e (vecAfter (row C step ok e) (table C step e) (binTail x)) (bits x) := by
  rw [row, ← vecAfter_append, bits_binTail hx]
  simpa [Collatz.Arctic.toBool] using valid_word C step ok e ([Letter.t] ++ binTail x)

/-- Evaluate at the initial state of the score summand. -/
private def column : Fin D → Arc := fun i => if i = e (.inl C.init) then 1 else 0

private lemma best_auto {x : ℕ} (hx : 0 < x) :
    Best (autoVal (row C step ok e) (table C step e) (column C e) x)
      (Score C C.init (bits x)) := by
  have h := valid_bits C step ok e hx (e (.inl C.init))
  rw [Equiv.symm_apply_apply] at h
  rw [autoVal_eq]
  simp [column, dotProduct]
  exact h

private lemma tracked {x : ℕ} (hx : 0 < x) (i : Q) :
    e (.inr i) ∈ suppF (vecAfter (row C step ok e) (table C step e) (binTail x)) ↔
      ok ((bits x).foldl step i) := by
  have h := (valid_bits C step ok e hx (e (.inr i))).visible
  rw [Equiv.symm_apply_apply] at h
  simpa [suppF, Runs] using h

end
end ScoreTable

open ScoreTable in
/-- The finite one-tape table evaluates the exact envelope on the bounded
domain. It remains finite on every positive input. Equal supports imply
equal membership in the domain, without any equality of values. -/
theorem score_bridge {G : ℕ → Prop} {F : ℕ → ℕ} (h : Profile G F) :
    ∃ (D : ℕ) (A : Interp D) (u c : Fin D → Arc),
      (∀ x, 0 < x → ∃ v, autoVal u A c x = Arc.fin v) ∧
      (∀ x, 0 < x → G x → autoVal u A c x = Arc.fin (F x)) ∧
      (∀ x y, 0 < x → 0 < y →
        suppF (vecAfter u A (binTail x)) = suppF (vecAfter u A (binTail y)) → (G x ↔ G y)) := by
  classical
  obtain ⟨q,C,zero,best⟩ := h.score
  obtain ⟨Q,⟨l,hl⟩,i,step,ok,mem⟩ := h.regular
  let : Fintype Q := Fintype.ofList l hl
  let e := Fintype.equivFin (Fin q ⊕ Q)
  refine ⟨_,table C step e,row C step ok e,column C e,?_,?_,?_⟩
  · intro x hx
    exact (finite_iff _).mp ((best_auto C step ok e hx).visible.mpr ⟨0,zero x hx⟩)
  · intro x hx hg
    have ha := best_auto C step ok e hx
    obtain ⟨v,hv⟩ := (finite_iff _).mp (ha.visible.mpr ⟨0,zero x hx⟩)
    obtain ⟨f,limit⟩ := best x hg
    exact le_antisymm (hv.le.trans (Arc.fin_le_fin.mpr (limit _ (ha.2 v hv)))) (ha.1 _ f)
  · intro x y hx hy eq
    rw [mem x hx, mem y hy, ← tracked C step ok e hx, ← tracked C step ok e hy, eq]

end SmallMachineRank.Heads
