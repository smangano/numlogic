import AffineWindows
import CollatzProof.Arctic.CoreGoodPoint

/-! Selecting the support and supplying the window estimates at the source. -/
namespace Collatz.Arctic.Heads
open MinIdeal Classical

variable {D : ℕ}

def Grid (F M J : ℕ) (δ : ℚ) (v : ℕ) :=
  ∀ t < M, WinClose (bitsMSB F v) (t * F / M) ((t+1) * F / M) J δ

theorem source_partition {ε : ℝ} (hε : 0 < ε) (small : ε ≤ 1/16)
    {J F g k h v : ℕ} {δ : ℚ} {β : List Bool} {top buf last : Word}
    (hl : β.length = k) (hb : buf.length = g) (hz : last.length = g)
    (large : 4 * (((top.length+1 : ℕ) : ℝ) + g + 12) ≤ ε * (8*k))
    (free : Grid F ⌈4/ε⌉₊ J δ v)
    (cells : Cells h β k ⌈4/ε⌉₊ J δ) :
    ∃ P, Upper.GoodPartition
      (top ++ bitsMSB F v ++ buf ++ (bitsMSB (parityOf β).length h ++ last)) P ε J δ := by
  let m := (parityOf β).length
  have mb : 8*k ≤ m := hl ▸ (parityOf_length_bounds β).1
  obtain ⟨w,e,c⟩ := part_numeric hε small (top.length+1) g F (g+m) k (by omega) large
  let bE := fun i => g + blockEnd β i
  have len : (bitsMSB m h ++ last).length = g+m := by
    rw [List.length_append,bitsMSB_length,hz,add_comm]
  have wh : (top ++ bitsMSB F v ++ buf ++ (bitsMSB m h ++ last)).length =
      ((top.length+1)-1) + F + g + (g+m) := by
    rw [List.length_append,len,List.length_append,hb,List.length_append,bitsMSB_length]
    omega
  refine ⟨_,x0_goodPartition (K := top.length+1) (b₀ := 0) (bE := bE) (k := k)
    _ _ _ _ ε J δ rfl (bitsMSB_length F v) hb len (ceil_four_div_pos hε)
      (ceil_four_div_pos hε) (by omega) ?_ ?_ ?_ ?_ free ?_ ?_ c ?_⟩
  · exact fun i i' le => Nat.add_le_add_left (blockEnd_mono β le) _
  · simp [bE,blockEnd,parityOf]
  · simp [bE,← hl,blockEnd_full,m]
  · intro i d
    dsimp [bE]
    have := blockEnd_sub_le β i d
    omega
  · intro j hj
    have win := cells j hj
    have ub : (parityOf β).length - blockEnd β (j * k / ⌈4/ε⌉₊) ≤
        (bitsMSB m h).length := by rw [bitsMSB_length]; exact Nat.sub_le _ _
    have shift := (winClose_append_shift [] (bitsMSB m h) last ub δ).mpr win
    simpa [bE,m,Nat.add_sub_add_left] using shift
  · rw [wh]; exact w
  · rw [wh]; exact e

def Aligned (A : Interp D) (X : Finset (Fin D)) (ws : List Bool) (middle : Word)
    (F v : ℕ) : Prop :=
  Dfa.run (supDelta A) (Dfa.run (supDelta A) X ((bitsMSB F v).map toBool))
    (middle.map toBool ++ ws) = Dfa.run (supDelta A) X ws

theorem steer_count (A : Interp D) (X : Finset (Fin D)) (ws : List Bool)
    (hw : ∀ q₀, Dfa.Recurrent (supDelta A) q₀ → ∀ (i : ZMod (Dfa.period (supDelta A) q₀))
      (v : List Bool), Dfa.img (supDelta A) (v ++ ws) (Dfa.classSet (supDelta A) q₀ i) =
        Dfa.img (supDelta A) ws (Dfa.classSet (supDelta A) q₀ (i + v.length)))
    (recX : Dfa.Recurrent (supDelta A) X) :
    ∃ L : ℕ, ∀ (v : Word) (F : ℕ), L ≤ F →
      ((F + v.length : ℕ) : ZMod (Dfa.period (supDelta A) X)) = 0 →
      2^(F-L) ≤ ((Finset.range (2^F)).filter (Aligned A X ws v F)).card := by
  obtain ⟨L,hL⟩ := Dfa.start_count _ ws hw recX
  refine ⟨L,fun v F hF per => ?_⟩
  have bound := hL [] (v.map toBool) F hF (by simpa using per)
  have e := card_range_bits F (fun b => Dfa.run (supDelta A) (Dfa.run (supDelta A) X b)
    (v.map toBool ++ ws) = Dfa.run (supDelta A) X ws)
  refine le_trans (le_trans ?_ (le_of_eq e.symm)) (Finset.card_le_card ?_)
  · simpa using bound
  · intro i hi
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨mem,eq⟩

/-- Recover the exact tracked support and visible rate before the marker. -/
theorem aligned_upper (A : Interp D) (u c : Fin D → Arc)
    {I : Set (BRel (Fin D))} (hI : IsMinIdeal (Mon (B0 A) (B1 A)) I)
    {E : BRel (Fin D)} (hei : E ∈ I) (he : E*E=E)
    (us : Word) (hus : IsDigits us) (htype : suppRel (ev A us) = E)
    (G : ℕ → Prop) (X : Finset (Fin D)) (τ : ℕ) (ws : List Bool) (z : Word) (α : ℝ)
    (hn : 0 ≤ α)
    (header : Dfa.run (supDelta A) (suppF u) ((binTail τ).map toBool) = X)
    (hmin : ∀ (x : ℕ) (pre : Word), 0 < x → binTail x = pre ++ us ++ z →
      suppF (vecAfter u A pre) = Dfa.run (supDelta A) X ws →
      G x ∧ α = alphaZ he A c z (hitSet he (suppV (vecAfter u A pre)))) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∃ δ : ℚ, 0 < δ ∧ ∃ Cu : ℝ, ∀ (F v x : ℕ) (middle : Word),
      IsDigits middle → 0 < x → z.length ≤ F →
      binTail x = binTail τ ++ bitsMSB F v ++ middle ++ ws.map ofBool ++ us ++ z →
      Aligned A X ws middle F v →
      (∃ P, Upper.GoodPartition (binTail x) P ε J δ) →
      G x ∧ ∀ V, autoVal u A c x = Arc.fin V →
        (V : ℝ) ≤ (α+C₁*ε) * lenT x + Cu := by
  obtain ⟨C,hC,up⟩ := upper_value A u c hI hei he us hus htype
  refine ⟨C,hC,?_⟩
  intro ε hε
  obtain ⟨J,δ,hδ,ub⟩ := up ε hε
  obtain ⟨Cu,hval⟩ := ub z
  refine ⟨J,δ,hδ,Cu,?_⟩
  rintro F v x middle hd pos long shape align ⟨P,hp⟩
  let w := binTail τ ++ bitsMSB F v ++ middle ++ ws.map ofBool
  have dig : IsDigits w := isDigits_append (isDigits_append
    (isDigits_append (isDigits_binTail _) (bitsMSB_isDigits _ _)) hd) (isDigits_ofBool _)
  have ret : suppF (vecAfter u A w) = Dfa.run (supDelta A) X ws := by
    rw [suppF_vecAfter_run u A w dig]
    simp only [w,List.map_append,map_toBool_ofBool,Dfa.run_append,header]
    simpa only [Aligned,Dfa.run_append] using align
  obtain ⟨ok,rate⟩ := hmin x w pos shape ret
  refine ⟨ok,?_⟩
  have cfg : alphaZ he A c z (cfgOf A he [] (suppF (vecAfter u A w))) = α := by
    rw [← hitSet_vecAfter_eq_cfgOf, List.append_nil,rate]
  exact point_upper A u c he us ε C Cu J δ z hval x w [] (by simpa [w] using shape)
    (isDigits_binTail _) P hp (by
      rw [shape]; simp only [w,List.length_append,List.length_nil,bitsMSB_length]; omega)
    α cfg (by positivity)

end Collatz.Arctic.Heads
