import OrbitRatio
import OrbitWindow
import LevelTwoBits

/-!
# Prescribe any high word before a real orbit appends high ones

The orbit consists of s odd ticks followed by e halvings. The construction
works for every canonical pattern at the high end of the seed, including
patterns with zero digits. Both run lengths can be aligned in advance.
-/

namespace SmallMachineRank.OrbitMarker
open SmallMachineU.EnvelopeLower
open SmallMachineRegular (width width_pos)
open CollatzDescent CollatzRunDescent

private lemma end_formula {u m H N J k n z c : ℕ}
    (hz : z = k+u*(m+1)) (eq : k*n+1 = (m+1)*N*J)
    (seed : u*(m*n) = H*J+c+1) :
    z*(m*n)-1 = (m+1)*((m*N+H)*J+c) := by
  have identity : z*(m*n) + m = (m+1)*((m*N+H)*J+c) + 1 + m := by
    calc
      _ = m*(k*n+1) + (m+1)*(u*(m*n)) := by rw [hz]; ring
      _ = _ := by rw [eq,seed]; ring
  omega

/-- Select aligned run lengths before fixing any lower cutoff on the orbit.
The same low word z occurs in the two actual positive inputs. -/
theorem prescribed_prefix (G : List Bool) (last : G.getLast? = some true)
    (D E : ℕ) (hD : 0 < D) :
    ∃ s e : ℕ, E < e ∧ D ∣ e ∧ D ∣ s ∧
      2^s*2^e*2^e < 3^s ∧
      ∃ H : ℕ, 0 < H ∧ bits H = G ∧ H < 2^width H ∧ 8*2^width H < 2^e ∧
        4*2^width H*(2^s*2^e*2^e) < (4*H+3)*3^s ∧
        (4*H+1)*3^s < 4*2^width H*(2^s*2^e*2^e) ∧
      ∀ B : ℕ, ∃ (x : ℕ) (z : List Bool),
        (∀ i ≤ s+e, B < iterate x i) ∧ bits x = z ++ G ∧
        bits (iterate x (s+e)) = z ++ G ++ List.replicate e true ∧
        width H ≤ width x ∧ iterate x (s+e) = (2^e-1)*2^(width x)+x ∧
        ∃ u, x+1 = 2^s*u ∧ 3^s*u = 2^e*iterate x (s+e)+1 := by
  obtain ⟨H,hH,hG⟩ := of_bits G last
  let h := width H
  have wh : 0 < h := width_pos.mpr hH
  have small : H < 2^h := Nat.lt_pow_two_of_testBit H fun i hi =>
    (SmallMachineU.top H (h-1) (by omega)).2 i (by omega)
  obtain ⟨s,e,he,de,ds,lo,hi⟩ := orbit_ratio H (2^h) D (E+8*2^h) small hD
  have big : 8*2^h < 2^e := by have : e < 2^e := Nat.lt_two_pow_self; omega
  have lt : 2^s*2^e*2^e < 3^s := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*2^h)
    exact lo.trans_le (Nat.mul_le_mul_right _ (by omega))
  refine ⟨s,e,by omega,de,ds,lt,H,hH,hG,small,big,lo,hi,?_⟩
  have ep : 0 < e := by omega
  let m := 2^e-1
  have hm : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_two_pow ep.ne')
  have v : 2^e = m+1 := (Nat.sub_add_cancel (Nat.two_pow_pos e)).symm
  have le : 2^s*2^e ≤ 3^s :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans lt.le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  have pow : 3^s = k+2^s*2^e := hk.trans (Nat.add_comm _ _)
  have odd : Odd k := by
    have odd₃ : 3^s % 2 = 1 := by rw [Nat.pow_mod,show 3%2 = 1 by decide,Nat.one_pow]
    have even : 2^s*2^e % 2 = 0 := by
      rw [← pow_add,show s+e = (s+e-1)+1 by omega,pow_succ,Nat.mul_mod_left]
    exact ⟨k/2,by omega⟩
  intro B
  obtain ⟨w,n,hw,eq⟩ := SyncCover.large_width odd e h (2^(s+e)*B)
  obtain ⟨left,right⟩ := orbit_window (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    v big small pow lo hi eq
  obtain ⟨c,seed⟩ := Nat.exists_eq_add_of_le left
  rw [Nat.succ_add] at seed
  have fits : c < 2^w := by rw [Nat.succ_mul] at right; omega
  have pos : 0 < m*n := by
    by_contra! bad
    rw [show m*n = 0 by omega,Nat.mul_zero] at left
    omega
  rw [v] at pow eq
  have factor := end_formula pow eq seed
  have step := iterate_odd_then_even_of_factor _ _ e _ pos (by rwa [v] : 3^s*(m*n)-1 =
    2^e*((m*2^h+H)*2^w+c))
  rw [seed,Nat.succ_eq_add_one,Nat.add_sub_cancel] at step
  have large : 2^(s+e)*B < H*2^w+c := by
    have := Nat.le_mul_of_pos_left (2^w) hH
    have : w < 2^w := Nat.lt_two_pow_self
    omega
  refine ⟨_,low_columns c w,SyncCover.above large,?_,?_,?_,?_,m*n,seed.symm,?_⟩
  · rw [bits_plus hH fits,hG]
  · rw [step,bits_plus (by positivity) fits,bits_plus hm small,
      show low_columns H h = bits H from rfl,hG,show bits m = _ from Depth.unary_bits e,
      List.append_assoc]
  · rw [width_plus hH fits]; omega
  · rw [step,width_plus hH fits,pow_add]
    change (m*2^h+H)*2^w+c = m*(2^h*2^w)+(H*2^w+c)
    ring
  · rw [step,v]
    have := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n := s)) pos
    omega

end SmallMachineRank.OrbitMarker
