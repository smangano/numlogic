import CollatzProof.Arctic.Gen.HTWFromKey
import CollatzProof.Arctic.Gen.KeyMain4
import CollatzProof.Arctic.CoreSigma
import SmallMachineRankHeadBuffer
import CollatzProof.Arctic.Gen.ModelT

/-! The inverse affine lifting needed when a prescribed suffix precedes
Nashida's expanding words preserves his general swap hypothesis. -/
namespace Collatz.Arctic.Heads
open Gen

noncomputable def field (s z : ℕ) (β : List Bool) : ℕ :=
  Classical.choose (SmallMachineRankHeadLift.affine_solve s z _ _ (tModel.R_lt β))

theorem field_lt (s z : ℕ) (β : List Bool) :
    field s z β < 2 ^ (parityOf β).length :=
  (Classical.choose_spec (SmallMachineRankHeadLift.affine_solve s z _ _ (tModel.R_lt β))).1

theorem field_spec (s z : ℕ) (β : List Bool) :
    (z + 3^s * field s z β) % 2 ^ (parityOf β).length = tModel.R β :=
  (Classical.choose_spec (SmallMachineRankHeadLift.affine_solve s z _ _ (tModel.R_lt β))).2

private theorem field_zmod (s z : ℕ) (β : List Bool) (m : ℕ) (hm : m = (parityOf β).length) :
    (field s z β : ZMod (2^m)) =
      ((tModel.R β : ZMod (2^m)) - z) * ((3 : ZMod (2^m))⁻¹)^s := by
  have eq : (z : ZMod (2^m)) + 3^s * (field s z β : ZMod (2^m)) = (tModel.R β : ZMod (2^m)) := by
    rw [← field_spec s z β, ← hm, ZMod.natCast_mod]
    push_cast
    rfl
  rw [← eq, add_sub_cancel_left, mul_comm ((3 : ZMod (2^m))^s), mul_assoc,
    ← mul_pow, km_three_inv, one_pow, mul_one]

theorem field_swap (s z : ℕ) : SwapR (field s z) 9 (7+s) := by
  intro φ χ
  let m := (parityOf (φ ++ [true,false] ++ χ)).length
  have e : m = (parityOf (φ ++ [false,true] ++ χ)).length := by
    simp [m, parityOf, blkX, blkY]
  rw [field_zmod s z _ m rfl, field_zmod s z _ m e, tModel_swap φ χ,
    ← add_assoc (terrasA _) 7 s, pow_add _ (_+7) s]
  ring

theorem field_prefix (s z : ℕ) (β γ : List Bool) :
    field s z (β ++ γ) % 2 ^ (parityOf β).length = field s z β := by
  let m := 2 ^ (parityOf β).length
  have dvd : m ∣ 2 ^ (parityOf (β ++ γ)).length :=
    Nat.pow_dvd_pow _ (by simp [parityOf])
  have eq : (z + 3^s * field s z (β ++ γ)) % m = (z + 3^s * field s z β) % m := by
    rw [← Nat.mod_mod_of_dvd _ dvd, field_spec, show m = _ from rfl, field_spec]
    exact tModel.R_prefix β γ
  have same : z + 3^s * field s z (β ++ γ) ≡ z + 3^s * field s z β [MOD m] := eq
  have cop : Nat.Coprime m (3^s) := (Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)))
  exact Eq.trans (Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' z same))
    (Nat.mod_eq_of_lt (field_lt s z β))


/-- No extra normality hypothesis is needed for the inverse affine lift. -/
theorem field_windows (s z : ℕ) : HTerrasWinR (field s z) :=
  hTerrasWinR_of_key _ (field_lt s z) (field_prefix s z)
    (hKeyTopR_of_swap _ (field_lt s z) (field_prefix s z) 9 (7+s) (by decide) (field_swap s z))

def Cells (h : ℕ) (β : List Bool) (k M J : ℕ) (δ : ℚ) : Prop :=
  ∀ j < M, WinClose (bitsMSB (parityOf β).length h)
    ((parityOf β).length - blockEnd β ((j + 1) * k / M))
    ((parityOf β).length - blockEnd β (j * k / M)) J δ

/-- Simultaneous window and expansion bounds on every sufficiently large block count. -/
theorem expanding_fields (s z : ℕ) :
    ∃ η : ℚ, 0 < η ∧ ∀ (M J : ℕ) (δ : ℚ), 1 ≤ M → 0 < δ →
    ∃ N : ℕ, ∀ k ≥ N, ∃ β : List Bool, β.length = k ∧
      Cells (field s z β) β k M J δ ∧
      2 ^ ((parityOf β).length + ⌈η * k⌉₊) ≤ 3 ^ terrasA (parityOf β) := by
  obtain ⟨η,hη,prob⟩ := fam_expansion_lln
  refine ⟨η,hη,?_⟩
  intro M J δ hM hδ
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  obtain ⟨n₁,w⟩ := field_windows s z [] J δ (1/(2*M)) (1/(4*M)) hδ
    (by positivity) (by positivity)
  obtain ⟨n₂,exp⟩ := prob [] (1/8) (by norm_num)
  refine ⟨n₁+n₂+2*M,?_⟩
  intro k hk
  let P := fun j (β : List Bool) => WinClose (bitsMSB (parityOf β).length (field s z β))
    ((parityOf β).length - blockEnd β ((j+1)*k/M))
    ((parityOf β).length - blockEnd β (j*k/M)) J δ
  have per : ∀ j < M, 1 - 1/(4*(M:ℚ)) ≤ Prσ [] k (P j) := by
    intro j hj
    have gap := sig_gap 0 j k M hM (by omega)
    simp only [zero_add] at gap
    exact w k (by omega) _ _ (Nat.zero_le _) gap (by simpa using sig_upper j k M hj)
  have all := sig_forall_lt [] k P (1/(4*M)) M per
  have mass : (M:ℚ)*(1/(4*(M:ℚ))) = 1/4 := by field_simp
  rw [mass] at all
  have e := exp k (by omega)
  have joint := sig_and [] k (fun β => ∀ j < M, P j β)
    (fun β => 2 ^ ((parityOf β).length + ⌈η*k⌉₊) ≤ 3 ^ terrasA (parityOf β))
  have pos : (0:ℚ) < _ := lt_of_lt_of_le (by linarith) joint
  obtain ⟨β,mem,h⟩ := exists_of_Prσ_pos [] k _ pos
  exact ⟨β,length_of_mem_blockChoices mem,h.1,h.2⟩

end Collatz.Arctic.Heads
