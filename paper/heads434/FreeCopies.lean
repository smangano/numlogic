import ScoreBridge
import CollatzProof.Arctic.CoreU

/-!
# A lower bound from the free bits of the source

A typical free block contains a linear number of overlapping occurrences
of the reversed pattern. Greedy selection, starting at the right, loses
a factor of at most the pattern length and gives a certificate of
disjoint packing in the low-first numeral. One exceptional set therefore
works for every choice of the surrounding digits, even when the rest of
the numeral depends on the free block.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower Collatz.Arctic Classical

variable {p : Bin}

private theorem pack_context {w : Bin} {n : ℕ} (h : Packs p w n) (a b : Bin) :
    Packs p (a ++ w ++ b) n := by
  induction h generalizing a with
  | zero => exact .zero _
  | more v _ ih =>
    simpa only [List.append_assoc,List.nil_append] using Packs.more (a ++ v) (ih [])

private theorem greedy (ne : p ≠ []) (w : Word) (s : Finset ℕ)
    (starts : ∀ i ∈ s, i + p.length ≤ w.length ∧
      window w i p.length = p.reverse.map ofBool) :
    ∃ n, Packs p (w.map Collatz.Arctic.toBool).reverse n ∧ s.card ≤ p.length * n := by
  have pos : 0 < p.length := List.length_pos_iff.mpr ne
  generalize heq : w.length = N
  induction N using Nat.strong_induction_on generalizing w s with
  | _ N ih =>
    by_cases empty : s = ∅
    · exact ⟨0,.zero _,by simp [empty]⟩
    have some := Finset.nonempty_iff_ne_empty.mpr empty
    let i := s.max' some
    obtain ⟨fit,hit⟩ := starts i (Finset.max'_mem s some)
    let t := s.filter fun j => j + p.length ≤ i
    have count : s.card ≤ t.card + p.length := by
      have incl : s ⊆ t ∪ Finset.Icc (i+1-p.length) i := by
        intro j hj
        have le : j ≤ i := Finset.le_max' s j hj
        simp only [Finset.mem_union, t, Finset.mem_filter, Finset.mem_Icc, hj, true_and]
        omega
      have le := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
      rw [Nat.card_Icc] at le
      omega
    have valid : ∀ j ∈ t, j + p.length ≤ (w.take i).length ∧
        window (w.take i) j p.length = p.reverse.map ofBool := by
      intro j hj
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hj
      refine ⟨by rw [List.length_take]; omega,?_⟩
      rw [← (starts j mem).2]
      unfold window
      rw [List.drop_take, List.take_take,min_eq_left (by omega)]
    obtain ⟨n,pack,bound⟩ :=
      ih (w.take i).length (by rw [List.length_take]; omega) (w.take i) t valid rfl
    refine ⟨n+1,?_,by rw [Nat.mul_succ]; omega⟩
    have split : w = w.take i ++ (p.reverse.map ofBool ++ (w.drop i).drop p.length) := by
      rw [← hit,window,List.take_append_drop,List.take_append_drop]
    have decomp := congrArg (fun u : Word => (u.map Collatz.Arctic.toBool).reverse) split
    simp only [List.map_append, List.reverse_append, map_toBool_ofBool,
      List.reverse_reverse] at decomp
    rw [decomp]
    exact .more _ pack

/-- Relate Nashida's overlapping count to the disjoint count in a whole
input, allowing the free block to occur at any position in the numeral. -/
theorem count_le_copies (ne : p ≠ []) {w : Word} {x : ℕ}
    (hx : 0 < x) (sub : w <:+: binTail x) :
    winCount w 0 w.length p.length (p.reverse.map ofBool) ≤ p.length * copies p ne x := by
  rw [winCount_eq_card]
  let s := (Finset.range (w.length + 1 - p.length - 0)).filter
    (fun i => window w (0+i) p.length = p.reverse.map ofBool)
  have starts : ∀ i ∈ s, i + p.length ≤ w.length ∧
      window w i p.length = p.reverse.map ofBool := by
    intro i hi
    simp only [s,Finset.mem_filter,Finset.mem_range,Nat.zero_add] at hi
    exact ⟨by omega,hi.2⟩
  obtain ⟨n,pack,bound⟩ := greedy ne w s starts
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply (copies_spec ne x).2
  obtain ⟨a,b,eq⟩ := sub
  rw [bits_binTail hx,← eq]
  simpa only [List.map_append,List.reverse_append,List.append_assoc] using
    pack_context pack (b.map Collatz.Arctic.toBool).reverse
      ((a.map Collatz.Arctic.toBool).reverse ++ [true])

/-- At every sufficiently large free width, all but a prescribed
fraction of the free choices force a linear number of copies. -/
theorem free_copies (ne : p ≠ []) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ζ : ℝ, 0 < ζ → ∃ F₀ : ℕ, ∀ F : ℕ, F₀ ≤ F →
      (((Finset.range (2^F)).filter (fun v => ¬ ∀ x : ℕ, 0 < x →
        bitsMSB F v <:+: binTail x → κ * F ≤ copies p ne x)).card : ℝ) ≤ ζ * 2^F := by
  let J := p.length
  let δ := (1 / (2:ℚ)^J) / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hJ : 0 < J := List.length_pos_iff.mpr ne
  have hJq : 0 < (J : ℚ) := Nat.cast_pos.mpr hJ
  let κ := δ / (J : ℚ)
  have hκ : 0 < κ := div_pos hδ hJq
  refine ⟨(κ : ℝ),by exact_mod_cast hκ,?_⟩
  intro ζ hζ
  obtain ⟨ε,hε,hεζ⟩ := exists_rat_btwn hζ
  obtain ⟨M₀,bad⟩ := win_bad_count J δ ε hδ (by exact_mod_cast hε)
  refine ⟨max M₀ (2*J),?_⟩
  intro F hF
  have hcount := bad F 0 F (by omega) (by omega) (by omega)
  have bound : (((Finset.range (2 ^ F)).filter
      (fun v => ¬ WinClose (bitsMSB F v) 0 F J δ)).card : ℝ) ≤ ε * 2 ^ F := by
    exact_mod_cast hcount
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_right hεζ.le (by positivity)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  obtain ⟨mem,poor⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  intro close
  apply poor
  intro x hx sub
  let w := bitsMSB F v
  let pattern := p.reverse.map ofBool
  let N := F + 1 - J - 0
  have enough : F ≤ 2*N := by unfold N; omega
  have pos : 0 < (N : ℚ) := Nat.cast_pos.mpr (by unfold N; omega)
  have incl : pattern ∈ wordsOfLen J :=
    mem_wordsOfLen_of (by simp [J,pattern]) (isDigits_ofBool _)
  have le := Finset.single_le_sum (f := fun u =>
    |(winCount w 0 F J u : ℚ) / N - 1 / 2^J|) (fun u _ => abs_nonneg _) incl
  have tv : |(winCount w 0 F J pattern : ℚ) / N - 1 / 2^J| ≤ 2*δ :=
    le.trans close.2.2
  have density : 2*δ ≤ (winCount w 0 F J pattern : ℚ) / N := by
    have eq : 4*δ = 1 / 2^J := by unfold δ; ring
    linarith only [eq,(abs_le.mp tv).1]
  have freq : δ * F ≤ (winCount w 0 F J pattern : ℚ) := by
    have h : (F : ℚ) ≤ 2*N := by exact_mod_cast enough
    linarith only [mul_le_mul_of_nonneg_left h hδ.le, (le_div_iff₀ pos).mp density]
  have packed := count_le_copies ne hx sub
  rw [bitsMSB_length] at packed
  have hp : (winCount w 0 F J pattern : ℚ) ≤ (J : ℚ) * copies p ne x := by
    exact_mod_cast packed
  have result : κ * F ≤ (copies p ne x : ℚ) := by
    unfold κ
    rw [div_mul_eq_mul_div,div_le_iff₀ hJq,mul_comm (copies p ne x : ℚ)]
    exact freq.trans hp
  exact_mod_cast result

end SmallMachineRank.Heads
