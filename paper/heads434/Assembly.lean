import Input
import Count
import Minimum
import Markers
import Select

/-! Putting the source and endpoint estimates on the same finite set of integers. -/
namespace Collatz.Arctic.Heads
open Classical MinIdeal SmallMachineRegular SmallMachineRank SmallMachineRank.Heads
open SmallMachineRank.Cone SmallMachineRank.HeadCount

private theorem align_length (n k l P : ℕ) (hp : 0 < P) :
    ∃ F : ℕ, n*k ≤ F ∧ F ≤ n*k+P ∧ ((F+l : ℕ) : ZMod P) = 0 := by
  let j := (P - (n*k+l)%P)%P
  have lt : j < P := Nat.mod_lt _ hp
  refine ⟨n*k+j,by omega,by omega,?_⟩
  have : NeZero P := ⟨hp.ne'⟩
  rw [ZMod.natCast_eq_zero_iff,show n*k+j+l = n*k+l+j by omega]
  exact Nat.dvd_of_mod_eq_zero (period_align P (n*k+l) hp).1

private theorem transfer_fraction {F : ℕ} {P Q : ℕ → Prop} {a : ℝ}
    (h : Fraction (Finset.range (2^F)) P a)
    (sub : ∀ v < 2^F, P v → Q v) : Fraction (Finset.range (2^F)) Q a := by
  apply le_trans h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  obtain ⟨mem,win⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨mem,sub v (Finset.mem_range.mp mem) win⟩

private theorem size_threshold (K g : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℕ, ∀ k ≥ t, 4*((K:ℝ)+g+12) ≤ ε*(8*k) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (4*((K:ℝ)+g+12)/(ε*8))
  refine ⟨t,?_⟩
  intro k hk
  have := (div_lt_iff₀ (by positivity : 0 < ε*8)).mp
    (lt_of_lt_of_le ht (Nat.cast_le.mpr hk))
  linarith

/-- Once the denominator of the steering fraction is known, all the thresholds
can be fixed before the expanding word and the high digits are chosen. -/
private theorem ready {D : ℕ} (A : Interp D) (u c : Fin D → Arc)
    (G : ℕ → Prop) (X : Finset (Fin D)) (ws : List Bool) (us z : Word) (τ : ℕ)
    (α C₁ ε Cu : ℝ) (J : ℕ) (δ : ℚ)
    (upper : ∀ (F v x : ℕ) (middle : Word),
      IsDigits middle → 0 < x → z.length ≤ F →
      binTail x = binTail τ ++ bitsMSB F v ++ middle ++ ws.map ofBool ++ us ++ z →
      Aligned A X ws middle F v →
      (∃ P, Upper.GoodPartition (binTail x) P ε J δ) →
      G x ∧ ∀ V, autoVal u A c x = Arc.fin V →
        (V : ℝ) ≤ (α+C₁*ε) * lenT x + Cu)
    (g d low h F k : ℕ) (pad : Word) (β : List Bool)
    (hpad : IsDigits pad) (hspell : bitsMSB g low = pad ++ (ws.map ofBool ++ us ++ z))
    (hl : β.length = k) (hε : 0 < ε) (small : ε ≤ 1/16) (long : z.length ≤ F)
    (large : 4*(((lenT τ+1:ℕ):ℝ) + g + 12) ≤ ε * (8*k))
    (cells : Cells h β k ⌈4/ε⌉₊ J δ)
    (v x : ℕ) (pos : 0 < x)
    (spell : binTail x = binTail τ ++ bitsMSB F v ++ bitsMSB g d ++
      bitsMSB (parityOf β).length h ++ bitsMSB g low)
    (ok : Aligned A X ws (bitsMSB g d ++ bitsMSB (parityOf β).length h ++ pad) F v)
    (grid : Grid F ⌈4/ε⌉₊ J δ v) :
    G x ∧ ∀ V, autoVal u A c x = Arc.fin V →
      (V : ℝ) ≤ (α+C₁*ε) * lenT x + Cu := by
  apply upper F v _ _ (isDigits_append (isDigits_append
    (bitsMSB_isDigits _ _) (bitsMSB_isDigits _ _)) hpad) pos long _ ok
  · rw [spell, List.append_assoc _ (bitsMSB (parityOf β).length h)]
    exact source_partition hε small hl (bitsMSB_length g d) (bitsMSB_length g low)
      large grid cells
  · rw [spell,hspell]
    simp only [List.append_assoc]

set_option maxHeartbeats 4000000 in
/-- The growth estimate on a positive fraction of each sufficiently late
scale. All the matrices and all thresholds are chosen before the free bits. -/
theorem batches (R : SmallMachineRank.Rel) (pat : Bin) (ne : pat ≠ [])
    (profile : Profile (Good R (copies pat ne)) (envelope R (copies pat ne)))
    (r B n : ℕ) (hn : 24 ≤ n) : Batch R (copies pat ne) r B n := by
  let G := Good R (copies pat ne)
  obtain ⟨D,A,u,c,_,score,track⟩ := score_bridge profile
  obtain ⟨I,hI,E,hei,he⟩ := exists_minIdeal_idem (B0 A) (B1 A)
  have hem : E ∈ Mon (B0 A) (B1 A) := hI.1.2.1 hei
  obtain ⟨us,hus,htype⟩ := exists_ustar A hem
  obtain ⟨ws,hw⟩ := Dfa.exists_wstar (supDelta A)
  obtain ⟨w₀,absorb⟩ := Dfa.exists_absorbing (supDelta A)
  obtain ⟨α,X,τ,z,hα,ht,hz,header,recX,source,dest⟩ :=
    minimum_rate G A u c (fun _ h => h.1) profile.factors track he us hus ws w₀ absorb
  obtain ⟨L,steer⟩ := steer_count A X ws hw recX
  let P := Dfa.period (supDelta A) X
  have hp : 0 < P := Dfa.period_pos _ _
  let K := lenT τ + 1
  have ht' : τ < 2^K := by
    unfold K
    rw [fam_lenT_eq_log]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let suffix := ws.map ofBool ++ us ++ z
  have digits : IsDigits suffix :=
    isDigits_append (isDigits_append (isDigits_ofBool _) hus) hz
  obtain ⟨g,lg,gr,p,hp₀,y,tails,mark⟩ := endpoint_markers r suffix.length us hus ws w₀
  obtain ⟨low,hlo,pad,hpad,hspell⟩ := padded g suffix digits lg
  let s₀ := CollatzDescent.oddCount low g
  let z₀ := CollatzDescent.iterate low g
  obtain ⟨η,hη,expands⟩ := expanding_fields s₀ z₀
  obtain ⟨C₁,hC,upper⟩ := aligned_upper A u c hI hei he us hus htype G X τ ws z α hα header source
  obtain ⟨κ,hκ,samples⟩ := sample_fraction ne L
  have eta : 0 < (η:ℝ) := by exact_mod_cast hη
  obtain ⟨eps,hpos,endgame⟩ := window_endgame (η := (η:ℝ)/2) (L := (n:ℝ)+36)
    hα hC hκ (by positivity) (by positivity)
  let ε := min eps (1/16)
  have heps : 0 < ε := by unfold ε; positivity
  obtain ⟨J,δ,hδ,bounds⟩ := upper ε heps
  obtain ⟨Cu,up⟩ := bounds
  obtain ⟨Cl,lows⟩ := end_selection D r g s₀ K P n A u c hI hei he us hus htype G α
    y tails (fun j => (mark j).2.1)
    (fun j x pre pos good eq => dest x pre _ _ pos good eq (mark j).1)
    p τ L hp₀ gr ht ht' hn (fun j => (mark j).2.2.2) η hη
  let M := ⌈4/ε⌉₊
  have hm : 1 ≤ M := ceil_four_div_pos heps
  obtain ⟨k₁,expand⟩ := expands M J δ hm hδ
  obtain ⟨k₂,sampleAt⟩ := samples M J δ hm hδ
  obtain ⟨k₃,lower⟩ := lows ε heps
  obtain ⟨k₄,finalize⟩ := endgame ε heps (min_le_left _ _) Cu Cl
  obtain ⟨k₅,big⟩ := size_threshold K g ε heps
  refine ⟨1/(4*2^L),by positivity,
    k₁+k₂+k₃+k₄+k₅+L+K+P+2*g+r+width B+z.length+1,?_⟩
  intro k hk
  obtain ⟨β,hβ,windows,expansion⟩ := expand k (by omega)
  let m := (parityOf β).length
  let s := terrasA (parityOf β)
  have bm : 8*k ≤ m ∧ m ≤ 11*k := by
    have := parityOf_length_bounds β
    rwa [hβ] at this
  let h := field s₀ z₀ β
  have hh : h < 2^m := field_lt _ _ _
  obtain ⟨F,free,flim,cong⟩ := align_length n k (g+m+pad.length) P hp
  have many : 24*k ≤ F := le_trans (Nat.mul_le_mul_right k hn) free
  obtain ⟨d,hd,e,orb⟩ := orbit g low p F τ hlo hp₀ β
  let x := start g low h m d F τ
  have info := fun v hv => spelling g low h m d F τ v hlo hh hd ht hv
  have lens (v : ℕ) (hv : v < 2^F) :
      lenT (x v) = K-1+F+g+m+g := by
    change (binTail (start g low h m d F τ v)).length = _
    rw [(info v hv).2]
    simp only [List.length_append,bitsMSB_length,K,lenT,Nat.add_sub_cancel]
  have zero (v : ℕ) : atTime (x v) (g+m) =
      finish F τ (e 0) (3^(s₀+s+CollatzDescent.oddCount p 0))
        (CollatzDescent.iterate p 0 % 2^(g-0)) (g-0) v :=
    (orb 0 (Nat.zero_le _)).2 v
  have bound (v : ℕ) (hv : v < 2^F) : width (x v) ≤ (n+13)*k := by
    rw [width_lenT (info v hv).1,lens v hv,Nat.add_mul]
    omega
  refine ⟨g+m,F,x,by omega,by omega,free,?_,bound,?_⟩
  · intro v w eq
    change atTime (x v) (g+m) = atTime (x w) (g+m) at eq
    rw [zero,zero] at eq
    exact inject_finish _ _ _ _ _ _ (by positivity) eq
  have terminal := lower k m s F (by omega) bm.1 bm.2 expansion
    (fam_terrasA_le_length _) free flim x ⟨e,orb⟩
  let middle := bitsMSB g d ++ bitsMSB m h ++ pad
  have align := steer middle F (by omega) (by
    have eq : middle.length = g+m+pad.length := by simp [middle,bitsMSB_length, Nat.add_assoc]
    rw [eq]; exact cong)
  have all := sampleAt F (by omega) (Aligned A X ws middle F) _ align terminal
  apply transfer_fraction all
  rintro v hv ⟨aligned,ends,grid,frequent⟩
  obtain ⟨positive,spell⟩ := info v hv
  obtain ⟨good,sourceBound⟩ := ready A u c G X ws us z τ α C₁ ε Cu J δ up g d low h
    F k pad β hpad hspell hβ heps (min_le_right _ _) (by omega) (big k (by omega))
    windows v (x v) positive spell aligned grid
  have src := sourceBound _ (score _ positive good)
  have size : g+m+r+width B < width (atTime (x v) (g+m)) := by
    rw [zero]
    exact (finish_large (t := g+m) (r := r) (B := B) ht (by positivity) (by omega) v).2
  have freq : κ*k ≤ copies pat ne (x v) := by
    have inc : (k:ℝ) ≤ F := by exact_mod_cast (by omega : k ≤ F)
    refine le_trans (mul_le_mul_of_nonneg_left inc hκ.le) (frequent _ positive ?_)
    rw [spell]
    exact ((List.infix_append_right.trans List.infix_append_left).trans
      List.infix_append_left).trans List.infix_append_left
  have len : (lenT (x v):ℝ) ≤ ((n:ℝ)+36)*k := by
    have lt : lenT (x v) ≤ (n+36)*k := by rw [lens v hv,Nat.add_mul]; omega
    exact_mod_cast lt
  have cond := finalize k (by omega) (R := R) (reward := copies pat ne)
    (r := r) (B := B) (S := g+m) (x := x v) good size freq len src
  have finished := cond (by
    intro i hi ok
    obtain ⟨growth,cap,value⟩ := ends i hi ok
    refine ⟨?_,?_,value ok _ (score _ ok.1 ok)⟩
    · rw [lens v hv]; exact growth
    · exact_mod_cast cap)
  obtain ⟨gain,err,test⟩ := finished
  obtain ⟨a,b,slack,pass⟩ := test_of_real test
  exact ⟨a,b,slack,gain,pass⟩

end Collatz.Arctic.Heads
