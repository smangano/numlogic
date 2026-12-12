import CollatzPairRecodingBridge
import CollatzPairIsolatedPulse

/-! A finite path with one isolated label 1 obstructs strict descent by any
same-clock rule reading the current label and a fixed number of future labels. -/

namespace CollatzPairLocalDescent

open CollatzBalancedPairs CollatzPairLocalRecoding CollatzPairRecodingBridge

/-- This statement even allows arbitrary output bits in the m+1 positions
whose input window can see the pulse. The rest of the output has one
common background bit. -/
theorem pulse_blocks_descent {m L k : Nat} {w v e f : Nat → Nat} {b : Nat}
    (hm : m ≤ L) (seed : w 0 = 7*8^L)
    (input : Path w e (L+1+k)) (output : Path v f (L+1+k))
    (isolated : ∀ i < L+1+k, e i = if i = L then 1 else 0)
    (bit : b ≤ 1)
    (left : ∀ i < L-m, f i = b) (right : ∀ j < k, f (L+1+j) = b)
    (long : (2*(7*8^m))*9^(m+1) < 8^k) : w 0 ≤ v 0 := by
  apply Nat.le_of_not_gt
  intro shrinks
  have dvd := constant_prefix_divides (v := v) (n := L-m) (b := b)
    (fun i hi => (output.link i (by omega)).trans (by rw [left i hi]))
  obtain ⟨h, hh⟩ := dvd
  rw [Nat.mul_comm] at hh
  let Q := 7*8^m
  have powpos : 0 < 8^(L-m) := Nat.pow_pos (by decide)
  have scaled : w 0 = Q*8^(L-m) := by
    rw [seed, Nat.mul_assoc, ← Nat.pow_add, show m+(L-m)=L by omega]
  have hpos : 0 < h := by
    have := output.start
    apply Nat.pos_of_ne_zero
    intro hz
    simp [show h = 0 by omega] at hh
    omega
  have upper : h ≤ Q := by
    exact Nat.le_of_mul_le_mul_right (show h * 8^(L-m) ≤ Q * 8^(L-m) by omega) powpos
  have init : correction h Q b w v 0 = 0 := seed_normalization hm seed hh
  have fit : (h+Q)*9^(m+1) < 8^k := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show h+Q ≤ 2*Q by omega)) long
  have after : L-m+(m+1)=L+1 := by omega
  have startPulse : correction h Q b w v (L-m) = 0 := by
    simpa using background_zero_end input output h Q b 0 (L-m) (by omega)
      (fun j hj => by simp [isolated j (by omega), show j ≠ L by omega])
      (by simpa using left) (by simpa [init] using powpos)
  obtain ⟨bz, back⟩ := terminal_pulse_scale input output h Q b (L-m) m k hpos bit
    (by omega) startPulse
    (fun j hj => by simp [isolated (L-m+j) (by omega), show L-m+j ≠ L by omega])
    (by simp [show L-m+m=L by omega, isolated L (by omega)])
    (fun j hj => by simp [after, isolated (L+1+j) (by omega), show L+1+j ≠ L by omega])
    (by simpa [after] using right) fit
  have same := Nat.le_antisymm upper back
  rw [bz, Nat.add_zero, same, ← scaled] at hh
  omega

/-- For every lookahead there is one positive input path, shared by all
rules of that width, on which every physical output starts at least as
high. The input has m additional labels so every output window is full. -/
theorem no_local_descent (m : Nat) :
    ∃ (L k : Nat) (w : Nat → Nat), m ≤ L ∧ k = 3*(m+1) ∧
      L < m+8^(k+m) ∧ w 0 = 7*8^L ∧
      Path w (fun i => if i = L then 1 else 0) (L+1+k+m) ∧
      ∀ (F : (Fin (m+1) → Nat) → Nat) (v : Nat → Nat),
        Path v (fun i => F (fun j => if i+j.val = L then 1 else 0)) (L+1+k) →
        w 0 ≤ v 0 := by
  let k := 3*(m+1)
  have long : (2*(7*8^m))*9^(m+1) < 8^k := by
    have le := Nat.pow_le_pow_left (by decide : 72 ≤ 512) m
    have hp := Nat.pow_pos (by decide : 0 < 512) (n := m)
    change (2*(7*8^m))*9^(m+1) < 8^(3*(m+1))
    rw [Nat.pow_succ 9, Nat.pow_mul, Nat.pow_succ (8^3)]
    calc
      2*(7*8^m)*(9^m*9) = (2*7*9)*(8^m*9^m) := by ac_rfl
      _ = 126*72^m := by rw [← Nat.mul_pow]
      _ < (8^3)^m*(8^3) := by change 126*72^m < 512^m*512; omega
  obtain ⟨L, w, hm, bounded, seed, hw⟩ :=
    CollatzPairIsolatedPulse.isolated_pulse_bounded m (k+m)
  rw [← Nat.add_assoc (L+1) k m] at hw
  refine ⟨L, k, w, hm, rfl, bounded, seed, hw, ?_⟩
  intro F v output
  let b := F (fun _ => 0)
  let f := fun (i : Nat) => F (fun j => if i+j.val = L then 1 else 0)
  have before : ∀ i < L-m, f i = b := by
    intro i hi
    apply congrArg F
    funext j
    have := j.isLt
    simp [show i+j.val ≠ L by omega]
  have after : ∀ j, f (L+1+j) = b := by
    intro j
    apply congrArg F
    funext p
    simp [show L+1+j+p.val ≠ L by omega]
  have kp : 0 < k := by dsimp [k]; omega
  have bit : b ≤ 1 := by
    have hb : f (L+1+0) ≤ 1 := output.bit _ (by omega)
    rwa [after] at hb
  have input : Path w (fun i => if i=L then 1 else 0) (L+1+k) :=
    ⟨hw.start, fun i hi => hw.bit i (by omega), fun i hi => hw.link i (by omega)⟩
  exact pulse_blocks_descent hm seed input output (fun _ _ => rfl) bit before
    (fun j _ => after j) long

/-- On the example input 10101, a two-label rule must repeat its two
answers. This residue gives the four least possible starts in the README. -/
theorem example_four_outputs {v f : Nat → Nat} (path : Path v f 4)
    (even : f 2 = f 0) (odd : f 3 = f 1) :
    v 0 % 4096 = (1927*f 0 + 2168*f 1) % 4096 := by
  have h₀ := path.link 0 (by decide)
  have h₁ := path.link 1 (by decide)
  have h₂ := path.link 2 (by decide)
  have h₃ := path.link 3 (by decide)
  change 8*v 1 = 9*v 0 + f 0 at h₀
  change 8*v 2 = 9*v 1 + f 1 at h₁
  change 8*v 3 = 9*v 2 + f 2 at h₂
  change 8*v 4 = 9*v 3 + f 3 at h₃
  have clear : v 0 + 4096*(4256*v 0 + 847*f 0 + 753*f 1) =
      (1927*f 0 + 2168*f 1) + 4096*(2657*v 4) := by omega
  calc
    v 0 % 4096 = (v 0 + 4096*(4256*v 0+847*f 0+753*f 1)) % 4096 :=
      (Nat.add_mul_mod_self_left _ _ _).symm
    _ = _ := (congrArg (fun n : Nat => n % 4096) clear).trans
      (Nat.add_mul_mod_self_left _ _ _)

end CollatzPairLocalDescent
