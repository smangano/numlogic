import SmallMachineBound

/-!
# The Gray-code rule of table 29132

After the first input zero the next state remembers one previous bit.
An initial run of d ones therefore changes just the low d+1 output bits
relative to the usual binary reflected Gray code.
-/

namespace SmallMachineGray
open SmallMachineSlow

def G (x : Nat) := x ^^^ (x / 2)
def M (d : Nat) := 2^d - 1

theorem hf : Flushes 29132 := by decide

private def prev (b : Bit) : State := if b = 0 then 2 else 1

private theorem split_eq {a b : Nat} (lo : a % 2 = b % 2) (hi : a / 2 = b / 2) :
    a = b := by omega

private theorem after_zero (x : Nat) (p : Bit) :
    scan 29132 (prev p) x = x ^^^ (2*x+p.val) := by
  have rows : ∀ a b, next 29132 (prev a) b = prev b ∧
      out 29132 (prev a) b = b.val ^^^ a.val := by decide
  induction x using Nat.strongRecOn generalizing p with
  | ind x ih =>
    by_cases z : x = 0
    · subst x
      rw [scan_zero]
      exact (by decide : ∀ b : Bit, flush 29132 (prev b) = 0 ^^^ (2*0+b.val)) p
    rw [scan_step hf, (rows _ _).1, ih (x/2) (by omega)]
    have lt : out 29132 (prev p) (low x) < 2 := Nat.mod_lt _ (by decide)
    apply split_eq
    · rw [show (x ^^^ (2*x+p.val)) % 2 = x%2 ^^^ ((2*x+p.val)%2) from
            Nat.xor_mod_two_pow (n := 1), show (2*x+p.val)%2 = p.val by omega]
      rw [(rows _ _).2] at lt ⊢
      simp only [low,Fin.val_mk] at lt ⊢
      omega
    · rw [Nat.xor_div_two,show (2*x+p.val)/2 = x by omega,
          show 2*(x/2)+(low x).val = x by simp only [low,Fin.val_mk]; omega]
      omega

private theorem odd (x : Nat) (hx : x%2 = 1) :
    tick 29132 x = (x/2)%2 + 2*tick 29132 (x/2) := by
  rw [tick_step hf, show low x = 1 from Fin.ext hx, show next 29132 0 1 = 0 by decide]
  have a : scan 29132 0 (x/2) % 2 = (x/2)%2 := by
    rw [scan_step hf, (by decide : ∀ b : Bit, out 29132 0 b = b.val)]
    simp only [low,Fin.val_mk]
    omega
  unfold tick
  omega

theorem tick_rule (x d : Nat) (h : x % 2^(d+1) = M d) :
    tick 29132 x = G x ^^^ M (d+1) := by
  induction d generalizing x with
  | zero =>
    have e : x%2 = 0 := h
    rw [tick_step hf, show low x = 0 from Fin.ext e,
      show next 29132 0 0 = prev 1 by decide, after_zero]
    unfold G
    apply split_eq
    · have xm : 2*(x/2)+(1 : Bit).val = x+1 := by simp; omega
      rw [xm, show M (0+1) = 1 from rfl]
      simp only [show ∀ a b : Nat, (a ^^^ b)%2 = a%2 ^^^ b%2 from
        fun _ _ => Nat.xor_mod_two_pow (n := 1),e,show (x+1)%2 = 1 by omega,
        Nat.zero_xor]
    · simp only [Nat.xor_div_two, show (2*(x/2)+(1 : Bit).val)/2 = x/2 by simp; omega,
        show M (0+1)/2 = 0 from rfl, Nat.xor_zero, Nat.xor_comm (x/2/2) (x/2)]
  | succ d ih =>
    have lowM (i : Nat) : M (i+1)%2 = 1 ∧ M (i+1)/2 = M i := by
      have := Nat.two_pow_pos i
      unfold M; rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ'] at h
    have e : x%2 = 1 := by
      have t := congrArg (· % 2) h
      simp only [Nat.mod_mul_right_mod] at t
      exact t.trans (lowM d).1
    have he : x/2 % 2^(d+1) = M d := by
      rw [← Nat.mod_mul_right_div_self, h, (lowM d).2]
    rw [odd x e, ih _ he]
    unfold G
    apply split_eq
    · simp only [show ∀ a b : Nat, (a ^^^ b)%2 = a%2 ^^^ b%2 from
        fun _ _ => Nat.xor_mod_two_pow (n := 1), e, (lowM (d+1)).1]
      rw [Nat.xor_comm 1, Nat.xor_assoc _ 1 1, Nat.xor_self,Nat.xor_zero]
      omega
    · rw [Nat.xor_div_two,Nat.xor_div_two,(lowM (d+1)).2]
      omega

theorem tick_small (x d : Nat) (h : x < M d) : tick 29132 x ≤ M d := by
  have ex (y n : Nat) (hy : y < M n) : ∃ i < n, y % 2^(i+1) = M i := by
    induction n generalizing y with
    | zero => simp [M] at hy
    | succ n ih =>
      rcases Nat.mod_two_eq_zero_or_one y with even | odd
      · exact ⟨0,Nat.zero_lt_succ _,even⟩
      have : y/2 < M n := by unfold M at *; rw [Nat.pow_succ] at hy; omega
      obtain ⟨i,hi,eq⟩ := ih _ this
      refine ⟨i+1,by omega,?_⟩
      rw [Nat.pow_succ']
      have a := Nat.mod_mul_right_div_self y 2 (2^(i+1))
      have b := Nat.mod_mul_right_mod y 2 (2^(i+1))
      rw [eq] at a
      have := Nat.two_pow_pos i
      unfold M at a ⊢
      rw [Nat.pow_succ _ i] at a b ⊢
      omega
  obtain ⟨i,hi,e⟩ := ex x d h
  rw [tick_rule _ _ e]
  have wi : M (i+1) < 2^d := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    have := Nat.two_pow_pos (i+1)
    unfold M; omega
  unfold G M at *
  have le := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (show x < 2^d by omega)
    (show x/2 < 2^d by omega)) wi
  omega

end SmallMachineGray
