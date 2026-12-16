import SmallMachineRankHigh

/-!
# A short prefix before W trailing ones, with high bits aligned

Among positive words ending in W ones choose a minimal one. No word
below it can end in q ones and be at least q bits longer. Otherwise
a loop against padding would put another such W-word below it.

Fix both leading ones, then keep the subset of comparator states
reachable by guessing the matching digits of the second word. The
first word's prefix between its leading one and final W ones can be
shortened to fewer than 2^q bits while preserving that subset.
-/
namespace SmallMachineRank.High
open SmallMachineRegular SmallMachineU.EnvelopeLower

variable {q : Nat} (D : DFA Bool q)

/-- Encode the reachable subset by its characteristic bits. -/
private theorem represent (p : Fin q → Prop) :
    ∃ z : Fin (2^q), ∀ i : Fin q, z.val.testBit i.val = true ↔ p i := by
  induction q with
  | zero => exact ⟨⟨0,by decide⟩,fun i => Fin.elim0 i⟩
  | succ q ih =>
    classical
    obtain ⟨z,hz⟩ := ih (fun i => p i.succ)
    let b := if p 0 then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> omega
    refine ⟨⟨2*z.val+b,by rw [Nat.pow_succ]; omega⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change (2*z.val+b).testBit 0 = true ↔ _
      rw [Nat.testBit_zero,decide_eq_true_eq]
      by_cases h : p 0 <;> simp [b,h]
    | succ j =>
      change (2*z.val+b).testBit j.val.succ = true ↔ _
      rw [Nat.testBit_succ,show (2*z.val+b)/2 = z.val by omega]
      exact hz j

private noncomputable def pack (p : Fin q → Prop) := Classical.choose (represent p)

private def has (z : Fin (2^q)) (i : Fin q) := z.val.testBit i.val = true

private theorem mem_pack (p : Fin q → Prop) (i : Fin q) :
    has (pack p) i ↔ p i := Classical.choose_spec (represent p) i

private noncomputable def step (z : Fin (2^q)) (a : Bool) :=
  pack (fun t : Fin q => ∃ s b, has z s ∧ D.step s (some a) (some b) = t)

private theorem run_subset (z : Fin (2^q)) (u : List Bool) (t : Fin q) :
    has (u.foldl (step D) z) t ↔
      ∃ s v, has z s ∧ u.length = v.length ∧ scan D s u v = t := by
  induction u generalizing z with
  | nil =>
    constructor
    · exact fun h => ⟨t,[],h,rfl,rfl⟩
    rintro ⟨s,v,hs,l,e⟩
    have : v = [] := List.eq_nil_of_length_eq_zero l.symm
    subst v
    exact (show s = t from e) ▸ hs
  | cons a u ih =>
    rw [List.foldl_cons,ih]
    simp only [step,mem_pack]
    constructor
    · rintro ⟨_,v,⟨s,b,h,rfl⟩,l,e⟩
      exact ⟨s,b::v,h,by rw [List.length_cons,List.length_cons,l],e⟩
    rintro ⟨s,v,h,l,e⟩
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [List.length_cons,List.length_cons] at l
      exact ⟨_,v,⟨s,b,h,rfl⟩,Nat.succ.inj l,e⟩

/-- Only the direction lifting a shortened run back to the original
one will be needed. -/
private theorem shorten (s : Fin q) (u : List Bool) :
    ∃ v : List Bool, v.length < 2^q ∧ ∀ b : List Bool, v.length = b.length →
      ∃ a : List Bool, u.length = a.length ∧ scan D s u a = scan D s v b := by
  let z := pack (fun i => i = s)
  let A : DFA Bool (2^q) :=
    ⟨z,fun t a _ => step D t (a.getD false),fun t => t = u.foldl (step D) z⟩
  have read (w : List Bool) : A.Accepts w 0 ↔ w.foldl (step D) z = u.foldl (step D) z := by
    have empty : bits 0 = [] := by decide +kernel
    unfold DFA.Accepts
    rw [empty]
    cases w <;> rfl
  obtain ⟨v,ok,len⟩ := short_name A 0 u ((read u).mpr rfl)
  rw [width,if_pos rfl,Nat.zero_add] at len
  refine ⟨v,len,?_⟩
  intro b lb
  have reached := (run_subset D z v (scan D s v b)).mpr
    ⟨s,b,(mem_pack _ s).mpr rfl,lb,rfl⟩
  rw [(read v).mp ok,run_subset] at reached
  obtain ⟨i,a,hi,la,e⟩ := reached
  have : i = s := (mem_pack (fun j => j = s) i).mp hi
  subst i
  exact ⟨a,la,e⟩


/-- In high-first order these are precisely the words ending in w ones. -/
private theorem trailing {H : Nat} (hh : 0 < H) (w : Nat) :
    (bits (H*2^w-1)).reverse = (bits (H-1)).reverse ++ List.replicate w true := by
  induction w with
  | zero => simp
  | succ w ih =>
    have more : bits (H*2^(w+1)-1) = true :: bits (H*2^w-1) := by
      have pos := Nat.mul_pos hh (Nat.two_pow_pos w)
      rw [Nat.pow_succ,← Nat.mul_assoc]
      let x := H*2^w*2-1
      have div : x/2 = H*2^w-1 := by unfold x; omega
      have on : x.testBit 0 = true := by rw [Nat.testBit_zero]; unfold x; simp; omega
      change bits x = _
      unfold bits
      rw [width,if_neg (by unfold x; omega),div,List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      change x.testBit i.val.succ = _
      rw [Nat.testBit_succ,div]
    rw [more,List.reverse_cons,ih,List.replicate_succ',List.append_assoc]

private theorem word_of (v : List Bool) :
    ∃ H : Nat, 0 < H ∧ (bits (H-1)).reverse = true :: v := by
  obtain ⟨n,_,e⟩ := of_bits (true::v).reverse (by rw [List.getLast?_reverse]; rfl)
  exact ⟨n+1,by omega,by rw [Nat.add_sub_cancel,e,List.reverse_reverse]⟩

/-- No accepted longer word with q trailing ones facing padding. -/
private def Safe (x : List Bool) : Prop :=
  ∀ v : List Bool, x.length ≤ (true::v).length →
    ¬D.final (scan D D.init x ((true::v) ++ List.replicate q true))

private theorem minimal {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y →
      (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y))
    (wf : WellFounded (Edge R)) {W : Nat} (hw : 0 < W) :
    ∃ H : Nat, 0 < H ∧ Safe D (bits (H*2^W-1)).reverse := by
  apply Classical.byContradiction
  intro none
  have impossible (x : Nat) : ∀ H : Nat, 0 < H → x = H*2^W-1 → False := by
    induction x using wf.induction with
    | h x ih =>
      rintro H hh rfl
      apply none
      refine ⟨H,hh,?_⟩
      intro v len acc
      have hx : 0 < H*2^W-1 := width_pos.mp (by rw [span hh]; omega)
      obtain ⟨A,ha,e⟩ := word_of v
      have gap : width (H*2^W-1) + q ≤ width (A*2^q-1) := by
        rw [List.length_reverse,bits_length,← e,List.length_reverse,bits_length] at len
        rw [span ha]
        omega
      rw [← e,← trailing ha] at acc
      obtain ⟨V,large,lower⟩ := pump_trailing D ha (Nat.le_refl q) gap acc W
      have hy : 0 < A*2^V-1 := width_pos.mp (by rw [span ha]; omega)
      apply ih _ ⟨hx,hy,(ok _ _ hx hy).mp lower⟩ (A*2^(V-W)) (Nat.mul_pos ha (Nat.two_pow_pos _))
      rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel large]
  exact impossible _ 1 (by decide) rfl

private theorem shorten_safe {u f : List Bool} (safe : Safe D ((true::u) ++ f)) :
    ∃ v : List Bool, v.length < 2^q ∧ Safe D ((true::v) ++ f) := by
  let s := D.step D.init (some true) (some true)
  obtain ⟨v,short,back⟩ := shorten D s u
  refine ⟨v,short,?_⟩
  intro w len acc
  rw [List.length_append,List.length_cons,List.length_cons] at len
  have l : v.length = (w.take v.length).length := by rw [List.length_take]; omega
  obtain ⟨a,la,e⟩ := back _ l
  apply safe (a ++ w.drop v.length) (by
    rw [List.length_append,List.length_cons,List.length_cons,List.length_append,List.length_drop]
    omega)
  rw [List.cons_append,List.cons_append,scan,List.append_assoc,
      scan_append _ _ _ _ _ _ la,e,← scan_append _ _ _ _ _ _ l,← List.append_assoc,
      List.take_append_drop]
  exact acc


/-- Turn the language condition back into a statement about the order.
Only the last q ones of the longer word need to be set aside. -/
private theorem no_lower {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y →
      (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y))
    {x : Nat} (hx : 0 < x) (safe : Safe D (bits x).reverse)
    (A w : Nat) (ha : 0 < A) (long : q ≤ w)
    (gap : width x + q ≤ width (A*2^w-1)) : ¬R x (A*2^w-1) := by
  let J := A*2^(w-q)
  have hj : 0 < J := Nat.mul_pos ha (Nat.two_pow_pos _)
  have split : A*2^w = J*2^q := by
    unfold J
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel long]
  rw [split] at gap ⊢
  have hx' := width_pos.mpr hx
  have hy : 0 < J*2^q-1 := width_pos.mp (by omega)
  rw [span hj] at gap
  have head : 0 < J-1 := width_pos.mp (by omega)
  obtain ⟨v,e⟩ := List.head?_eq_some_iff.mp
    (show (bits (J-1)).reverse.head? = some true by rw [List.head?_reverse,bits_last head])
  intro less
  have acc := (ok _ _ hx hy).mpr less
  rw [trailing hj,e] at acc
  exact safe v (by rw [← e,List.length_reverse,List.length_reverse,bits_length,bits_length]; omega) acc

/-- For every W > 0 some seed of width at most W + 2^q ends in W ones
and excludes a lower word q bits wider ending in q ones. -/
theorem flank_bound {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y →
      (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y))
    (wf : WellFounded (Edge R)) (W : Nat) (hw : 0 < W) :
    ∃ H : Nat, 0 < H ∧ width (H*2^W-1) ≤ W+2^q ∧
      ∀ A w : Nat, 0 < A → q ≤ w → width (H*2^W-1)+q ≤ width (A*2^w-1) →
        ¬R (H*2^W-1) (A*2^w-1) := by
  obtain ⟨H,hh,safe⟩ := minimal D ok wf hw
  by_cases one : H = 1
  · subst H
    have len : width (1*2^W-1) = W := by
      rw [span (by decide : 0 < 1),Nat.sub_self,width.eq_1 0,if_pos rfl,Nat.zero_add]
    exact ⟨1,by decide,by rw [len]; exact Nat.le_add_right _ _,
      no_lower D ok (width_pos.mp (by omega)) safe⟩
  have pos : 0 < H-1 := by omega
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp
    (show (bits (H-1)).reverse.head? = some true by rw [List.head?_reverse,bits_last pos])
  rw [trailing hh,e] at safe
  obtain ⟨v,short,keep⟩ := shorten_safe D safe
  obtain ⟨J,hj,e'⟩ := word_of v
  have len : width (J-1) = v.length+1 := by
    rw [← bits_length,← List.length_reverse,e',List.length_cons]
  rw [← e',← trailing hj] at keep
  refine ⟨J,hj,by rw [span hj]; omega,no_lower D ok ?_ keep⟩
  exact width_pos.mp (by rw [span hj]; omega)

theorem flank {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y →
      (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ C : Nat, ∀ W : Nat, 0 < W → ∃ H : Nat, 0 < H ∧ width (H*2^W-1) ≤ W+C ∧
      ∀ A w : Nat, 0 < A → q ≤ w → width (H*2^W-1)+q ≤ width (A*2^w-1) →
        ¬R (H*2^W-1) (A*2^w-1) :=
  ⟨2^q,flank_bound D ok wf⟩

end SmallMachineRank.High
