import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq

/-!
# Aligning the gap between exponents

Group the normalized powers of three by their position in [1,2) and
by the residue of the binary exponent minus the ternary exponent.
A repeated pair gives close powers with a prescribed divisor of the
exponent gap. Taking modulus one recovers the original A bins.
-/

namespace SmallMachineRank.Depth

/-- A relative error bound also holds at every lower precision. -/
lemma tighten {a k x y : ℕ} (ha : a ≤ k) (h : k*x < (k+1)*y) :
    a*x < (a+1)*y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  by_cases xy : y ≤ x
  · have := Nat.mul_le_mul_left d xy
    simp only [Nat.add_mul,Nat.one_mul] at h ⊢
    omega
  · have := Nat.mul_le_mul_left a (show x ≤ y by omega)
    rw [Nat.succ_mul]
    omega

/-- A pair of close powers whose exponent difference is divisible by L. -/
private lemma near_powers_mod (A L : ℕ) (hA : 0 < A) (hL : 0 < L) :
    ∃ b d : ℕ, 0 < b ∧ b ≤ A*L ∧ L ∣ d-b ∧
      A*3^b < (A+1)*2^d ∧ A*2^d < (A+1)*3^b := by
  let l (i : ℕ) := (3^i : ℕ).log2
  let f (i : ℕ) := A*3^i / 2^l i
  have pos (i : ℕ) : 0 < 2^l i := Nat.two_pow_pos _
  have lo (i : ℕ) : A ≤ f i :=
    (Nat.le_div_iff_mul_le (pos i)).mpr
      (Nat.mul_le_mul_left A (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))))
  have hi (i : ℕ) : f i < A*2 := by
    apply (Nat.div_lt_iff_lt_mul (pos i)).mpr
    have h : 3^i < 2^(l i+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.mul_comm] at h
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h hA
  let key (i : ℕ) := (f i, (l i-i) % L)
  have repeat_bin : ∃ i j, i < j ∧ j ≤ A*L ∧ key i = key j := by
    have card : (Finset.Ico A (A*2) ×ˢ Finset.range L).card <
        (Finset.range (A*L+1)).card := by
      rw [Finset.card_product,Nat.card_Ico,Finset.card_range,Finset.card_range,
        show A*2-A = A by omega]
      exact Nat.lt_succ_self _
    obtain ⟨i,hi',j,hj',ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := key) card (fun n _ => Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨lo n,hi n⟩, Finset.mem_range.mpr (Nat.mod_lt _ hL)⟩)
    rw [Finset.mem_range] at hi' hj'
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · exact ⟨i,j,less,by omega,eq⟩
    · exact ⟨j,i,more,by omega,eq.symm⟩
  obtain ⟨i,j,ij,hj,same⟩ := repeat_bin
  have eq : f i = f j := congrArg Prod.fst same
  have residue : l i-i ≡ l j-j [MOD L] := congrArg Prod.snd same
  have lij : l i ≤ l j := by
    have h : 2^l i < 2^(l j+1) :=
      Nat.lt_of_le_of_lt (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide) : 0 < 3^i)))
        (Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 3) ij) Nat.lt_log2_self)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)
  obtain ⟨b,ib⟩ := Nat.exists_eq_add_of_le ij.le
  obtain ⟨d,id⟩ := Nat.exists_eq_add_of_le lij
  have div : L ∣ d-b := by
    have ilo : i ≤ l i := by
      have h : 2^i < 2^(l i+1) :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i) Nat.lt_log2_self
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)
    rw [show d-b = (l j-j)-(l i-i) by omega]
    exact residue.dvd'
  have scale : 2^l j = 2^l i * 2^d := by rw [id,Nat.pow_add]
  have scale3 : A*3^j = A*3^i * 3^b := by rw [ib,Nat.pow_add,Nat.mul_assoc]
  have bin (n : ℕ) : f n * 2^l n ≤ A*3^n ∧ A*3^n < (f n+1)*2^l n :=
    ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (pos n)).mp (Nat.lt_succ_self (f n))⟩
  obtain ⟨li,ui⟩ := bin i
  obtain ⟨lj,uj⟩ := bin j
  rw [← eq,scale,scale3,← Nat.mul_assoc] at lj uj
  refine ⟨b,d,by omega,by omega,div,tighten (lo i) ?_,tighten (lo i) ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 3^b := by ac_rfl
      _ < (f i+1) * 2^l i * 2^d := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ li) uj
      _ = _ := by ac_rfl
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^l i)
    calc
      _ = f i * 2^l i * 2^d := by ac_rfl
      _ < (f i+1) * 2^l i * 3^b :=
        Nat.lt_of_le_of_lt lj (Nat.mul_lt_mul_of_pos_right ui (Nat.pow_pos (by decide)))
      _ = _ := by ac_rfl

/-- Finite version of the normalized-bin argument in CollatzPowerPrefixes. -/
lemma near_powers (A : ℕ) (hA : 0 < A) :
    ∃ b d : ℕ, 0 < b ∧ b ≤ A ∧ 3^b ≠ 2^d ∧
      A*3^b < (A+1)*2^d ∧ A*2^d < (A+1)*3^b := by
  obtain ⟨b,d,hb,le,_,hi,lo⟩ := near_powers_mod A 1 hA (by decide)
  rw [Nat.mul_one] at le
  refine ⟨b,d,hb,le,?_,hi,lo⟩
  intro he
  have h3 : 3^b % 2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,Nat.one_pow]
  cases d with
  | zero =>
    have := Nat.pow_lt_pow_right (by decide : 1 < 3) hb
    simp at he
    omega
  | succ d =>
    rw [he,Nat.pow_succ,Nat.mul_mod_left] at h3
    omega

/-- At precision at least two, the binary exponent must be larger. -/
lemma more_twos {A m n : ℕ} (hA : 2 ≤ A) (hm : 0 < m) (close : A*3^m < (A+1)*2^n) :
    m < n := by
  by_contra! le
  have over : 3*2^m ≤ 2*3^m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,pow_add,pow_one,pow_one]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have := tighten hA close
  omega

/-- A near return of (3/2)^s to a power of two with exponent a positive multiple of L. -/
theorem aligned_ticks (N L : ℕ) (hN : 3 ≤ N) (hL : 0 < L) :
    ∃ s e : ℕ, 0 < s ∧ s ≤ N*L ∧ 0 < e ∧ L ∣ e ∧
      (N-1)*2^(s+e) < N*3^s ∧ N*3^s < (N+1)*2^(s+e) := by
  obtain ⟨s,d,hs,cap,div,hi,lo⟩ := near_powers_mod N L (by omega) hL
  have lt := more_twos (by omega : 2 ≤ N) hs hi
  refine ⟨s,d-s,hs,cap,Nat.sub_pos_of_lt lt,div,?_⟩
  rw [Nat.add_sub_of_le lt.le]
  have lower := tighten (show N-1 ≤ N by omega) lo
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at lower
  exact ⟨lower,hi⟩

end SmallMachineRank.Depth
