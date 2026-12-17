import SmallMachineRankHeadBuffer
import CollatzProof.Arctic.CoreU
import CollatzProof.Arctic.FamilyDigits

/-!
# Common markers in a band of endpoint suffixes

Transcribe the arithmetic window placement to Nashida's high-first words.
The residue and all the endpoint suffixes are chosen before any long
source or any high extension is selected.
-/

namespace SmallMachineRank.Heads

open SmallMachineRankHeadLift Collatz.Arctic

/-- Split a fixed-length binary word at an interior window, retaining
all zeros at the high end and inside the window. -/
private lemma split_marker (v n i m : ℕ) (hv : v < 2^n) (room : i+m ≤ n) :
    bitsMSB n v = bitsMSB (n-(i+m)) (v / 2^(i+m)) ++ bitsMSB m (v / 2^i % 2^m)
      ++ bitsMSB i (v % 2^i) := by
  have h := fam_bitsMSB_three n (n-(i+m)) i v (by omega) hv
  rw [show n-(n-(i+m)) = i+m by omega, show i+m-i = m by omega, pow_add,
    Nat.mod_mul_right_div_self] at h
  rwa [pow_add]

/-- For every possible landing time, the low suffix has the same
absorbing/aligning word before the marker. The following bits can vary
with the time but do not depend on the free high bits. -/
theorem endpoint_markers (r g₀ : ℕ) (us : Word) (hus : IsDigits us)
    (wstar w₀ : List Bool) :
    ∃ g ≥ g₀, r ≤ g ∧ ∃ p < 2^g, ∃ y z : Fin r → Word, ∀ j,
      (w₀.map ofBool ++ wstar.map ofBool) <:+ y j ∧ IsDigits (y j) ∧ IsDigits (z j) ∧
      bitsMSB (g-j.val) (CollatzDescent.iterate p j.val % 2^(g-j.val)) = y j ++ us ++ z j := by
  let M := w₀.map ofBool ++ wstar.map ofBool
  have hd : IsDigits M := isDigits_append (isDigits_ofBool _) (isDigits_ofBool _)
  let m := (M ++ us).length
  have mem : M ++ us ∈ wordsOfLen m := mem_wordsOfLen_of rfl (isDigits_append hd hus)
  rw [← image_bitsMSB] at mem
  obtain ⟨b,hb,spell⟩ := Finset.mem_image.mp mem
  let n := r + g₀
  let g := n + n*m
  obtain ⟨p,hp,places⟩ := marked_residues n m (fun _ => b)
    (fun _ _ => Finset.mem_range.mp hb)
  have room (j : Fin r) : j.val*m + m ≤ g-j.val := by
    have le := Nat.mul_le_mul_right m (show j.val < n by unfold n; omega)
    rw [Nat.succ_mul] at le
    unfold g n
    unfold n at le
    omega
  let v (j : Fin r) := CollatzDescent.iterate p j.val % 2^(g-j.val)
  let up (j : Fin r) := bitsMSB (g-j.val-(j.val*m+m)) (v j / 2^(j.val*m+m))
  let lo (j : Fin r) := bitsMSB (j.val*m) (v j % 2^(j.val*m))
  refine ⟨g,by unfold g n; omega,by unfold g n; omega,p,hp,fun j => up j ++ M,lo,?_⟩
  intro j
  refine ⟨List.suffix_append _ _,isDigits_append (bitsMSB_isDigits _ _) hd,bitsMSB_isDigits _ _,?_⟩
  have hit : v j / 2^(j.val*m) % 2^m = b := places j.val (by unfold n; omega)
  have h := split_marker (v j) (g-j.val) (j.val*m) m (Nat.mod_lt _ (by positivity)) (room j)
  rw [hit, spell, ← List.append_assoc _ M us] at h
  exact h

end SmallMachineRank.Heads
