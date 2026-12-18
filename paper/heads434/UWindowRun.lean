import LevelTwoFinite
import SmallMachineUMersenne

/-!
# Repeated end windows on the convergent five-state machine

Read canonical words low bit first. During the rising part of a Mersenne
orbit we sample at times separated by L. Any two sampled widths differ
by a multiple of L. Some two samples agree at the high end, and all still
have a long run of low ones. Restart at the earlier of the matching samples.
-/

namespace SmallMachineRank.Depth.UWindow
open SmallMachineRegular (width width_pos)
open SmallMachineU SmallMachineU.EnvelopeLower

def high (k x : ℕ) := (bits x).drop (width x - k)

theorem high_length {k x : ℕ} (h : k ≤ width x) : (high k x).length = k := by
  rw [high, List.length_drop, bits_length]
  omega

theorem high_last {k x : ℕ} (hk : 0 < k) (h : k ≤ width x) :
    (high k x).getLast? = some true := by
  have pos : 0 < x := width_pos.mp (by omega)
  rw [high, List.getLast?_drop, bits_length, ite_eq_right (by omega), bits_last pos]

private theorem two_samples {k : ℕ} (w : ℕ → List Bool)
    (len : ∀ i ≤ 2^k, (w i).length = k) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2^k ∧ w i = w j := by
  let f (i : Fin (2^k+1)) (r : Fin k) : Bool :=
    (w i.val)[r.val]'(by rw [len i.val (by omega)]; exact r.isLt)
  have count : Fintype.card (Fin k → Bool) < Fintype.card (Fin (2^k+1)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨i,j,diff,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  have eq : w i.val = w j.val := by
    apply List.ext_getElem
    · rw [len i.val (by omega), len j.val (by omega)]
    intro r hr _
    rw [len i.val (by omega)] at hr
    exact congrFun same ⟨r,hr⟩
  rcases Nat.lt_or_gt_of_ne (fun h : i.val = j.val => diff (Fin.ext h)) with lt | gt
  · exact ⟨i,j,lt,by omega,eq⟩
  · exact ⟨j,i,gt,by omega,eq.symm⟩

private theorem rising {t n : ℕ} (le : t ≤ n) :
    width (orbit (2^n-1) t) = n+t := by
  induction t with
  | zero => exact mersenne_width_input n
  | succ t ih =>
    rw [orbit, width_odd (mersenne_odd n t (by omega)), ih (by omega), Nat.add_assoc]

private theorem bottom {t n b : ℕ} (le : t+b ≤ n) :
    (bits (orbit (2^n-1) t)).take b = List.replicate b true := by
  let x := orbit (2^n-1) t
  have dvd : 2^b ∣ x+1 := by
    apply (first_odd_iff x b).mp
    intro i hi
    unfold x
    rw [← orbit_add]
    exact mersenne_odd n _ (by omega)
  have rem : x % 2^b = 2^b-1 := by
    have pos := Nat.two_pow_pos b
    obtain ⟨m,h⟩ := dvd
    cases m with
    | zero => simp at h
    | succ m =>
      rw [Nat.mul_succ] at h
      rw [show x = (2^b-1) + 2^b*m by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  change (bits x).take b = _
  have size : width x = n+t := rising (by omega)
  apply List.ext_getElem
  · rw [List.length_take, bits_length, size, min_eq_left (by omega), List.length_replicate]
  intro i _ hi
  rw [List.length_replicate] at hi
  have bit := Nat.testBit_mod_two_pow x b i
  rw [rem, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and] at bit
  simpa [bits] using bit.symm

/-- No modular or periodic behavior of the top bits is assumed. -/
theorem repeat_high (k n L : ℕ) (pos : 0 < L) (size : k + 2^k*L ≤ n) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2^k*L ∧ L ∣ j-i ∧
      high k (orbit (2^n-1) i) = high k (orbit (2^n-1) j) := by
  let w (i : ℕ) := high k (orbit (2^n-1) (i*L))
  have len : ∀ i ≤ 2^k, (w i).length = k := by
    intro i hi
    have u := Nat.mul_le_mul_right L hi
    apply high_length
    rw [rising (by omega)]
    omega
  obtain ⟨i,j,lt,le,eq⟩ := two_samples w len
  exact ⟨i*L,j*L,Nat.mul_lt_mul_of_pos_right lt pos,Nat.mul_le_mul_right _ le,
    Nat.dvd_sub (dvd_mul_left L j) (dvd_mul_left L i),eq⟩

/-- Every sufficiently long initial rise contains an aligned segment.
At time t the low n-t bits are ones, so a low window can grow with width. -/
theorem segment (k n L : ℕ) (low : ℕ → ℕ) (pos : 0 < L)
    (size : k + 2^k*L ≤ n)
    (room : ∀ w ≥ n, low w + (k + 2*(2^k*L)) ≤ w) :
    ∃ x e : ℕ, 0 < e ∧ e ≤ 2^k*L ∧ L ∣ e ∧ n ≤ width x ∧
      (∀ t ≤ e, width (orbit x t) = width x + t) ∧
      high k x = high k (orbit x e) ∧
      (bits x).take (low (width x)) = List.replicate (low (width x)) true ∧
      (bits (orbit x e)).take (low (width (orbit x e))) =
        List.replicate (low (width (orbit x e))) true := by
  obtain ⟨i,j,ij,bound,div,eq⟩ := repeat_high k n L pos size
  have bot (t : ℕ) (ht : t ≤ j) :
      (bits (orbit (2^n-1) t)).take (low (width (orbit (2^n-1) t))) =
        List.replicate (low (width (orbit (2^n-1) t))) true := by
    rw [rising (by omega)]
    apply bottom
    have := room (n+t) (by omega)
    omega
  refine ⟨orbit (2^n-1) i,j-i,by omega,by omega,div,?_,?_,?_,bot i ij.le,?_⟩
  · rw [rising (by omega)]; omega
  · intro t ht
    rw [← orbit_add, rising (by omega), rising (by omega), Nat.add_assoc]
  · rwa [← orbit_add, Nat.add_sub_of_le ij.le]
  · rw [← orbit_add, Nat.add_sub_of_le ij.le]
    exact bot j le_rfl

end SmallMachineRank.Depth.UWindow
