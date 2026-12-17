import CollatzProof.Arctic.CoreLowFam
import CollatzProof.Arctic.HSPMain

/-!
# Simultaneous endpoint bounds for the independent-head argument

We use one common high input ν throughout. A different affine multiplier,
offset and fixed low word are allowed for every endpoint. Only marginal
total variation is used, before restricting to the successful sources.
-/

namespace Collatz.Arctic.Heads

open MinIdeal Classical

/-- Proportion bound on a finite sample, without a nonempty side condition. -/
def Fraction (X : Finset ℕ) (P : ℕ → Prop) (a : ℝ) : Prop :=
  a * X.card ≤ ((X.filter P).card : ℝ)

private theorem fraction_mono {X : Finset ℕ} {P Q : ℕ → Prop} {a b : ℝ}
    (h : Fraction X P a) (le : b ≤ a) (imp : ∀ x ∈ X, P x → Q x) : Fraction X Q b := by
  refine (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans (h.trans ?_)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right X imp)

/-- Intersect a source constraint with every endpoint constraint.
The failure bound for each endpoint refers to the entire sample. -/
theorem fraction_inter {r : ℕ} {X : Finset ℕ} {P : ℕ → Prop} {Q : Fin r → ℕ → Prop}
    {ρ δ : ℝ} (hp : Fraction X P ρ) (hq : ∀ j, Fraction X (Q j) (1 - δ)) :
    Fraction X (fun x => P x ∧ ∀ j, Q j x) (ρ - r * δ) := by
  let bad (j : Fin r) := X.filter (fun x => ¬ Q j x)
  have bad_le (j : Fin r) : ((bad j).card : ℝ) ≤ δ * X.card := by
    have eq : ((X.filter (Q j)).card : ℝ) + (bad j).card = X.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := X) (Q j)
    have h := hq j
    unfold Fraction at h
    linarith
  have sum_le : ((Finset.univ.biUnion bad).card : ℝ) ≤ (r : ℝ) * δ * X.card := by
    calc
      _ ≤ ∑ j : Fin r, ((bad j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := bad))
      _ ≤ ∑ _ : Fin r, δ * X.card := Finset.sum_le_sum (fun j _ => bad_le j)
      _ = _ := by simp [mul_assoc]
  let pred : ℕ → Prop := fun x => P x ∧ ∀ j, Q j x
  let joint := X.filter pred
  have sub : X.filter P ⊆ joint ∪ Finset.univ.biUnion bad := by
    intro x hx
    obtain ⟨hx,px⟩ := Finset.mem_filter.mp hx
    by_cases all : ∀ j, Q j x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,show pred x from ⟨px,all⟩⟩)
    · obtain ⟨j,hj⟩ := not_forall.mp all
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hj⟩⟩)
  have split : ((X.filter P).card : ℝ) ≤ joint.card + ((Finset.univ.biUnion bad).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold Fraction at hp
  unfold Fraction
  have haux : (ρ - r * δ) * X.card ≤ (joint.card : ℝ) := by linarith
  convert haux using 1
  congr 2
  ext; simp [joint,pred]

/-- High part before appending a fixed suffix. -/
def high (F τ e Q x : ℕ) : ℕ := e + Q * (τ * 2^F + x)

/-- The j-th endpoint has this form when the low input has been steered. -/
def finish (F τ e Q p g x : ℕ) : ℕ := p + 2^g * high F τ e Q x

private theorem high_range {F K τ e Q b Δ x : ℕ}
    (hτ : 1 ≤ τ) (hτ' : τ < 2^K) (he : e < Q) (hx : x < 2^F)
    (hb : 2^(b+Δ+K) ≤ Q) :
    2^b ≤ high F τ e Q x / 2^(F+K) ∧ high F τ e Q x / 2^(F+K) < Q := by
  have base : 2^(b+K) ≤ Q := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hb
  have lo : 2^F ≤ τ * 2^F + x := le_trans (Nat.le_mul_of_pos_left _ hτ) (Nat.le_add_right _ _)
  have hi : τ * 2^F + x + 1 ≤ 2^(F+K) := by
    have := Nat.mul_le_mul_right (2^F) hτ'
    rw [Nat.succ_mul] at this
    rw [Nat.add_comm F K, Nat.pow_add]
    omega
  unfold high
  constructor
  · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, show b+(F+K) = b+K+F by omega,
      pow_add _ (b+K)]
    exact (Nat.mul_le_mul base lo).trans (Nat.le_add_left _ _)
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := Nat.mul_le_mul_left Q hi
    rw [Nat.mul_succ] at this
    omega

private theorem high_split {F K τ e Q b Δ x : ℕ}
    (hτ : 1 ≤ τ) (hτ' : τ < 2^K) (he : e < Q) (hx : x < 2^F)
    (hb : 2^(b+Δ+K) ≤ Q) (hb' : Q < 2^(b+Δ+K+1)) :
    let H := high F τ e Q x
    0 < H ∧ (binTail (H / 2^(F+K) / 2^b)).length ≤ K+Δ ∧
      binTail H = binTail (H / 2^(F+K) / 2^b) ++ bitsMSB b (H / 2^(F+K) % 2^b) ++
        bitsMSB K (H / 2^F % 2^K) ++ bitsMSB F (H % 2^F) := by
  intro H
  obtain ⟨lo,hi⟩ := high_range hτ hτ' he hx hb
  have hp : 1 ≤ H / 2^(F+K) / 2^b := (Nat.one_le_div_iff (by positivity)).mpr lo
  have h1 : 1 ≤ H / 2^(F+K) := le_trans (Nat.two_pow_pos _) lo
  have hFK : 2^(F+K) ≤ H := (Nat.one_le_div_iff (by positivity)).mp h1
  have hK : 2^K ≤ H / 2^F := by
    rw [Nat.le_div_iff_mul_le (by positivity), ←pow_add, add_comm K F]
    exact hFK
  have hF : 2^F ≤ H := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hFK
  refine ⟨lt_of_lt_of_le (Nat.two_pow_pos _) hF, ?_, ?_⟩
  · have hz : H / 2^(F+K) / 2^b < 2^(K+Δ+1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show K+Δ+1+b = b+Δ+K+1 by omega]
      exact hi.trans hb'
    exact Nat.le_of_lt_succ (fam_lenT_lt (by omega) hz)
  · rw [fam_binTail_divmod H F hF, fam_binTail_divmod (H / 2^F) K hK,
      Nat.div_div_eq_div_mul, ← pow_add, fam_binTail_divmod (H / 2^(F+K)) b lo]

private theorem tv_top_nat (F K τ e Q b Δ : ℕ) (hb : 2^(b+Δ+K) ≤ Q) :
    ∑ v ∈ Finset.range (2^b),
      |((((Finset.range (2^F)).filter (fun x =>
        high F τ e Q x / 2^(F+K) % 2^b = v)).card : ℝ) / (2:ℝ)^F) - 1/2^b| ≤
      (3:ℝ)/2^Δ + 4 * Q / 2^(F+K) := by
  have h := EndDigits.end_digits_tv_sharp Q e τ 0 (F+K) K 0 b Δ (by omega) hb
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, Nat.add_zero] at h
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  rw [show (2:ℝ)^2 = 4 by norm_num] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro v _
  congr 5

private theorem tv_bottom_nat (F K τ e Q : ℕ) (odd : Q % 2 = 1) (v : ℕ) (hv : v < 2^F) :
    ((Finset.range (2^F)).filter (fun x => high F τ e Q x % 2^F = v)).card = 1 := by
  have h := EndDigits.mid_bits_card Q e τ 0 (F+K) K 0 odd (by omega) v (by simpa using hv)
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, Nat.add_zero, Nat.div_one] at h
  convert h using 2
  congr 2

variable {D : ℕ}

/-- Only endpoints in the regular domain need the score inequality. -/
def ScoreBound (u : Fin D → Arc) (A : Interp D) (c : Fin D → Arc)
    (G : ℕ → Prop) (α ε C : ℝ) (x : ℕ) : Prop :=
  G x → ∀ V : ℕ, autoVal u A c x = Arc.fin V → (α - ε) * lenT x - C ≤ V

private theorem endpoint_value (u : Fin D → Arc) (A : Interp D) (c : Fin D → Arc)
    {E : BRel (Fin D)} (hE : E * E = E) (G : ℕ → Prop)
    (us y z : Word) (hUs : suppRel (ev A us) = E)
    (α ε C : ℝ) (hε : 0 < ε)
    (hmin : ∀ (x : ℕ) (pre : Word), 0 < x → G x → binTail x = pre ++ y ++ us ++ z →
      α ≤ alphaZ hE A c z (cfgOf A hE y (suppF (vecAfter u A pre))))
    {x : ℕ} {pre : Word} (hx : 0 < x)
    (shape : binTail x = pre ++ y ++ us ++ z)
    (low : Lower.LowerAt u A hE us z ε C (binTail x)) :
    ScoreBound u A c G α ε (max C 0) x := by
  intro hg V val
  rw [autoVal_eq, shape] at val
  rw [shape] at low
  have low' : Lower.LowerAt u A hE us z ε (max C 0) (pre ++ y ++ us ++ z) := by
    intro i hi j hj hle a ha v hv
    exact le_trans (sub_le_sub_left (le_max_left C 0) _) (low i hi j hj hle a ha v hv)
  have bound := lower_value u c A hE us z (pre ++ y) ε (max C 0) hε
    (le_max_right C 0) hUs low' V val
  rw [hitSet_vecAfter_eq_cfgOf] at bound
  have minRate := hmin x pre hx hg shape
  unfold lenT
  rw [shape]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (sub_le_sub minRate le_rfl) (Nat.cast_nonneg _)) le_rfl) bound


/-- Endpoint estimate at one fixed suffix. Both long random blocks are
taken from a single odd affine image of x, with the intervening bits
left arbitrary. The sample has not been restricted to successful sources. -/
theorem single (A : Interp D) (u c : Fin D → Arc)
    {I : Set (BRel (Fin D))} (hI : IsMinIdeal (Mon (B0 A) (B1 A)) I)
    {E : BRel (Fin D)} (hEI : E ∈ I) (hE : E * E = E) (us : Word)
    (hus : IsDigits us) (hUs : suppRel (ev A us) = E)
    (G : ℕ → Prop) (α : ℝ) (K Δ : ℕ) (y z : Word) (hy : IsDigits y)
    (hmin : ∀ (x : ℕ) (pre : Word), 0 < x → G x → binTail x = pre ++ y ++ us ++ z →
      α ≤ alphaZ hE A c z (cfgOf A hE y (suppF (vecAfter u A pre)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
      ∀ (F τ p g e Q b : ℕ) (δ : ℝ),
      1 ≤ τ → τ < 2^K → L ≤ F →
      p < 2^g → bitsMSB g p = y ++ us ++ z →
      L ≤ b → e < Q → Q % 2 = 1 → 2^(b+Δ+K) ≤ Q →
      Q < 2^(b+Δ+K+1) → ((3 : ℝ)/2^Δ + 4 * Q / 2^(F+K))/2 ≤ δ →
      Fraction (Finset.range (2^F))
        (fun x => ScoreBound u A c G α ε C (finish F τ e Q p g x)) (1 - (δ + ε)) := by
  obtain ⟨C,lemma66⟩ := Lower.lemma_56_11_2 hsp_holds A u hI hEI hE us hus hUs
    (y ++ us) z (isDigits_append hy hus) (List.suffix_append _ _) (K+Δ)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro ε hε
  obtain ⟨L,estimate⟩ := lemma66 ε hε
  refine ⟨L,?_⟩
  intro F τ p g e Q b δ ht ht' hF hp hs hL he ho hb hb' hδ
  let X := Finset.range (2^F)
  let H := high F τ e Q
  let g₀ := fun x => binTail (H x / 2^(F+K) / 2^b)
  let g₁ := fun x => bitsMSB K (H x / 2^F % 2^K)
  let B₁ := fun x => bitsMSB b (H x / 2^(F+K) % 2^b)
  let B₂ := fun x => bitsMSB F (H x % 2^F)
  have split (x : ℕ) (hx : x ∈ X) :
      0 < H x ∧ (g₀ x).length ≤ K+Δ ∧
      binTail (H x) = g₀ x ++ B₁ x ++ g₁ x ++ B₂ x :=
    high_split ht ht' he (Finset.mem_range.mp hx) hb hb'
  have tv₁ : Lower.TVClose X B₁ b (((3 : ℝ)/2^Δ + 4 * Q / 2^(F+K))/2) := by
    refine tv_bitsMSB X b (fun x => H x / 2^(F+K) % 2^b)
      (fun _ _ => Nat.mod_lt _ (by positivity)) _ ?_
    unfold X
    rw [Finset.card_range]
    push_cast
    exact tv_top_nat F K τ e Q b Δ hb
  have tv₂ : Lower.TVClose X B₂ F 0 :=
    tv_bitsMSB_exact F (fun x => H x % 2^F) (fun _ _ => Nat.mod_lt _ (by positivity))
      (tv_bottom_nat F K τ e Q ho)
  have freq := estimate b F hL hF X g₀ g₁ B₁ B₂ _ _
    (fun x hx => (split x hx).2.1)
    (fun _ _ => ⟨bitsMSB_isDigits _ _,by simp [g₁,bitsMSB_length]⟩)
    (fun _ _ => bitsMSB_mem_wordsOfLen _ _) (fun _ _ => bitsMSB_mem_wordsOfLen _ _) tv₁ tv₂
  refine fraction_mono (P := fun x => Lower.LowerAt u A hE us z ε C
    (g₀ x ++ B₁ x ++ g₁ x ++ B₂ x ++ (y ++ us) ++ z))
    (a := 1 - ((3 : ℝ)/2^Δ + 4 * Q / 2^(F+K))/2 - 0 - ε)
    freq (by linarith) ?_
  intro x hx bound
  obtain ⟨pos,_,eq⟩ := split x hx
  have shape : binTail (finish F τ e Q p g x) = binTail (H x) ++ y ++ us ++ z := by
    unfold finish
    rw [binTail_add_mul g p (H x) pos hp, hs]
    simp only [List.append_assoc]
  have pos' : 0 < finish F τ e Q p g x :=
    Nat.add_pos_right p (Nat.mul_pos (Nat.two_pow_pos _) pos)
  apply endpoint_value u A c hE G us y z hUs α ε C hε hmin pos' shape
  rw [shape,eq, List.append_assoc _ y us]
  exact bound

/-- A single error constant and length threshold work simultaneously for
every one of the r possible final ticks, even after intersecting with a
source event of density at least ρ. -/
theorem simultaneous {r D : ℕ} (A : Interp D) (u c : Fin D → Arc)
    {I : Set (BRel (Fin D))} (hI : IsMinIdeal (Mon (B0 A) (B1 A)) I)
    {E : BRel (Fin D)} (hEI : E ∈ I) (hE : E * E = E) (us : Word)
    (hus : IsDigits us) (hUs : suppRel (ev A us) = E)
    (G : ℕ → Prop) (α : ℝ) (K Δ : ℕ) (y z : Fin r → Word) (hy : ∀ j, IsDigits (y j))
    (hmin : ∀ (j : Fin r) (x : ℕ) (pre : Word), 0 < x → G x →
      binTail x = pre ++ y j ++ us ++ z j →
      α ≤ alphaZ hE A c (z j) (cfgOf A hE (y j) (suppF (vecAfter u A pre)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
      ∀ (F τ : ℕ) (p g e Q b : Fin r → ℕ) (P : ℕ → Prop) (δ ρ : ℝ),
      1 ≤ τ → τ < 2^K → L ≤ F →
      (∀ j, p j < 2^(g j) ∧ bitsMSB (g j) (p j) = y j ++ us ++ z j ∧
        L ≤ b j ∧ e j < Q j ∧ Q j % 2 = 1 ∧ 2^(b j+Δ+K) ≤ Q j ∧
        Q j < 2^(b j+Δ+K+1) ∧ ((3 : ℝ)/2^Δ + 4 * Q j / 2^(F+K))/2 ≤ δ) →
      Fraction (Finset.range (2^F)) P ρ →
      Fraction (Finset.range (2^F)) (fun x => P x ∧ ∀ j,
        ScoreBound u A c G α ε C (finish F τ (e j) (Q j) (p j) (g j) x))
        (ρ - r * (δ + ε)) := by
  have per := fun j => single A u c hI hEI hE us hus hUs G α K Δ (y j) (z j) (hy j) (hmin j)
  choose C hC many using per
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro ε hε
  choose L estimates using fun j => many j ε hε
  refine ⟨Finset.univ.sup L, ?_⟩
  intro F τ p g e Q b P δ ρ ht ht' hF cond source
  apply fraction_inter (Q := fun j x => ScoreBound u A c G α ε (∑ i, C i)
    (finish F τ (e j) (Q j) (p j) (g j) x)) source
  intro j
  have l : L j ≤ Finset.univ.sup L := Finset.le_sup (f := L) (Finset.mem_univ j)
  obtain ⟨hp, htail, hlen, he, hodd, hb, hb', htv⟩ := cond j
  have one := estimates j F τ (p j) (g j) (e j) (Q j) (b j) δ ht ht'
    (l.trans hF) hp htail (l.trans hlen) he hodd hb hb' htv
  refine fraction_mono one le_rfl ?_
  intro x _ bound good V val
  have le : C j ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)
  exact le_trans (sub_le_sub le_rfl le) (bound good V val)

end Collatz.Arctic.Heads
