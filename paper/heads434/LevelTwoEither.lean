import LevelTwoTilt
import LevelTwoAlign

/-!
# Aligned gains with arbitrarily many leading ones at one end

An approximation from below permits an all-ones seed. For an
approximation from above, rounding the seed coefficient down from the
target boundary gives the extra leading ones at the endpoint instead.
-/

namespace SmallMachineRank.Depth
open CollatzDescent

/-- The high h and low b bits of an n-bit field are disjoint and all ones. -/
def Framed (n h b x : ℕ) : Prop :=
  h+b ≤ n ∧ (2^h-1)*2^(n-h) ≤ x ∧ x < 2^n ∧ x % 2^b = 2^b-1

private lemma framed_shift {m h b t z : ℕ} (room : h+b ≤ m+t)
    (lo : (2^h-1)*2^m < 2^h*z) (hi : z ≤ 2^m)
    (low : (z*2^t-1) % 2^b = 2^b-1) : Framed (m+t) h b (z*2^t-1) := by
  have bot : (2^h-1)*2^(m+t-h) < z*2^t := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^h)
    rw [Nat.mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega),
      pow_add _ m,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right lo (Nat.two_pow_pos _)
  have top := Nat.mul_le_mul_right (2^t) hi
  rw [← pow_add] at top
  have := Nat.two_pow_pos (m+t)
  exact ⟨room,by omega,by omega,low⟩

/-- When the power of three falls just below the target, the seed
may be taken to consist entirely of ones. -/
lemma below_orbit {s e h : ℕ}
    (lo : (2^h-1)*2^(s+e) < 2^h*3^s) (hi : 3^s ≤ 2^(s+e)) (k b B : ℕ) :
    ∃ x a : ℕ, B ≤ a ∧ (∀ i ≤ s, B < iterate x i) ∧
      Framed a k b x ∧ Framed (a+e) h b (iterate x s) := by
  let t := h+k+b+B+1
  obtain ⟨above,finish,low⟩ := odd_window_run (H := 1) (by decide) s (show B < t by omega)
  simp only [one_mul] at above finish low
  obtain ⟨xb,yb⟩ := low b (by omega)
  refine ⟨2^s*2^t-1,s+t,by omega,above,?_,?_⟩
  · apply framed_shift (by omega) _ le_rfl xb
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt (Nat.two_pow_pos k) (by decide)) (Nat.two_pow_pos _)
  · rw [finish] at yb
    rw [finish,show s+t+e = s+e+t by omega]
    exact framed_shift (by omega) lo hi yb

/-- Fix the tick and positive aligned gain before choosing how many
ones to require at the other end, the common suffix and the cutoff. -/
theorem either_orbit (h L : ℕ) (hh : 0 < h) (hL : 0 < L) :
    ∃ s e : ℕ, 0 < s ∧ s ≤ (2^(h+1)-1)*L ∧ 0 < e ∧ L ∣ e ∧
      ∀ k b B : ℕ, 0 < k →
      ∃ x a : ℕ, B ≤ a ∧ (∀ i ≤ s, B < iterate x i) ∧
        ((Framed a h b x ∧ Framed (a+e) k b (iterate x s)) ∨
         (Framed a k b x ∧ Framed (a+e) h b (iterate x s))) := by
  have hp : 1 < 2^h := Nat.one_lt_two_pow hh.ne'
  have enough : 3 ≤ 2^(h+1)-1 := by rw [pow_succ]; omega
  obtain ⟨s,e,hs,cap,he,div,lo,hi⟩ := aligned_ticks _ L enough hL
  refine ⟨s,e,hs,cap,he,div,?_⟩
  intro k b B hk
  rcases Nat.lt_or_ge (2^(s+e)) (3^s) with lt | le
  · have bound := tighten (show 2^h-1 ≤ 2^(h+1)-1 by rw [pow_succ]; omega) hi
    rw [Nat.sub_add_cancel hp.le] at bound
    obtain ⟨x,a,ba,hb,kb,above,xl,xu,yl,yu,xb,yb⟩ := tilted_orbit hh hk lt bound b B
    exact ⟨x,a,ba,above,Or.inl ⟨⟨hb,xl,xu,xb⟩,⟨kb,yl,yu,yb⟩⟩⟩
  · have bound : (2^h-1)*2^(s+e) < (2^h-1+1)*3^s := by
      apply tighten (show 2^h-1 ≤ 2^(h+1)-1-1 by rw [pow_succ]; omega)
      rwa [Nat.sub_add_cancel (show 1 ≤ 2^(h+1)-1 by omega)]
    rw [Nat.sub_add_cancel hp.le] at bound
    obtain ⟨x,a,ba,above,ends⟩ := below_orbit bound le k b B
    exact ⟨x,a,ba,above,Or.inr ends⟩

end SmallMachineRank.Depth
