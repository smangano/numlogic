import SmallMachineBound

/-!
# A second proof that 29132 cycles, without the Gray code

Let M d = 2^d - 1. Below 2^d only the word M d can leave the d-bit range
in one tick. No word at all is sent to M d when d is even. So an orbit
that has made one tick never passes an even width, and the d-bit range
with d even is closed once M d itself is left out.

The proof reads the transition table directly. It uses neither the XOR
formula nor any power of the map.
-/

namespace SmallMachineShut
open SmallMachineSlow SmallMachineBound

def M (d : Nat) := 2^d - 1

theorem hf : Flushes 29132 := by decide

private theorem r00 : next 29132 0 0 = 1 ∧ out 29132 0 0 = 0 := by decide
private theorem r01 : next 29132 0 1 = 0 ∧ out 29132 0 1 = 1 := by decide
private theorem r10 : next 29132 1 0 = 2 ∧ out 29132 1 0 = 1 := by decide
private theorem r11 : next 29132 1 1 = 1 ∧ out 29132 1 1 = 0 := by decide
private theorem r20 : next 29132 2 0 = 2 ∧ out 29132 2 0 = 0 := by decide
private theorem r21 : next 29132 2 1 = 1 ∧ out 29132 2 1 = 1 := by decide
private theorem z0 : scan 29132 0 0 = 2 := by rw [scan_zero]; decide
private theorem z1 : scan 29132 1 0 = 1 := by rw [scan_zero]; decide
private theorem z2 : scan 29132 2 0 = 0 := by rw [scan_zero]; decide

private theorem lows (x : Nat) : (x % 2 = 0 ∧ low x = 0) ∨ (x % 2 = 1 ∧ low x = 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact Or.inl ⟨h, Fin.ext h⟩
  · exact Or.inr ⟨h, Fin.ext h⟩

private theorem s0e {x : Nat} (h : low x = 0) :
    scan 29132 0 x = 2 * scan 29132 1 (x/2) := by rw [scan_step hf,h,r00.1,r00.2]; omega
private theorem s0o {x : Nat} (h : low x = 1) :
    scan 29132 0 x = 1 + 2 * scan 29132 0 (x/2) := by rw [scan_step hf,h,r01.1,r01.2]
private theorem s1e {x : Nat} (h : low x = 0) :
    scan 29132 1 x = 1 + 2 * scan 29132 2 (x/2) := by rw [scan_step hf,h,r10.1,r10.2]
private theorem s1o {x : Nat} (h : low x = 1) :
    scan 29132 1 x = 2 * scan 29132 1 (x/2) := by rw [scan_step hf,h,r11.1,r11.2]; omega
private theorem s2e {x : Nat} (h : low x = 0) :
    scan 29132 2 x = 2 * scan 29132 2 (x/2) := by rw [scan_step hf,h,r20.1,r20.2]; omega
private theorem s2o {x : Nat} (h : low x = 1) :
    scan 29132 2 x = 1 + 2 * scan 29132 1 (x/2) := by rw [scan_step hf,h,r21.1,r21.2]

private theorem M_succ (d : Nat) : M (d+1) = 1 + 2 * M d := by
  have := Nat.two_pow_pos d
  unfold M; rw [Nat.pow_succ]; omega

/-- State 1 never writes the zero word. -/
private theorem one_pos (x : Nat) : scan 29132 1 x ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; rw [z1]; decide
    rcases lows x with ⟨_,h⟩ | ⟨_,h⟩
    · rw [s1e h]; omega
    · rw [s1o h]; have := ih (x/2) (by omega); omega

/-- State 0 never writes a solid block of ones. -/
private theorem zero_not (x : Nat) : ∀ d, scan 29132 0 x ≠ M d := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d e
    by_cases z : x = 0
    · subst x; rw [z0] at e
      cases d with
      | zero => simp [M] at e
      | succ d => rw [M_succ] at e; omega
    rcases lows x with ⟨_,h⟩ | ⟨_,h⟩
    · rw [s0e h] at e
      have := one_pos (x/2)
      cases d with
      | zero => simp [M] at e; omega
      | succ d => rw [M_succ] at e; omega
    · rw [s0o h] at e
      cases d with
      | zero => simp [M] at e
      | succ d => rw [M_succ] at e; exact ih (x/2) (by omega) d (by omega)

/-- Writing d ones from states 1 and 2 alternates between those states,
so the state that starts the block fixes the parity of its length. -/
private theorem block (x : Nat) : ∀ d,
    (scan 29132 1 x = M d → d % 2 = 1) ∧ (scan 29132 2 x = M d → d % 2 = 0) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d
    cases d with
    | zero => exact ⟨fun e => absurd e (one_pos x), fun _ => rfl⟩
    | succ d =>
      rw [M_succ]
      by_cases z : x = 0
      · subst x; rw [z1,z2]
        refine ⟨fun e => ?_, fun e => by omega⟩
        cases d with
        | zero => rfl
        | succ d => rw [M_succ] at e; omega
      have i := ih (x/2) (by omega) d
      rcases lows x with ⟨_,h⟩ | ⟨_,h⟩
      · rw [s1e h, s2e h]
        exact ⟨fun e => by have := i.2 (by omega); omega, fun e => by omega⟩
      · rw [s1o h, s2o h]
        exact ⟨fun e => by omega, fun e => by have := i.1 (by omega); omega⟩

/-- **The shut door.** A solid block of ones of even length has no predecessor. -/
theorem no_parent (x d : Nat) (e : tick 29132 x = M d) : d % 2 = 1 := by
  rw [tick_step hf] at e
  rcases lows x with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] at e
  · rw [r00.1] at e; exact (block _ _).1 e
  · rw [r01.1] at e; exact absurd e (zero_not _ _)

private theorem body (k : Nat) : ∀ x < 2^k,
    scan 29132 1 x < 2^(k+1) ∧ scan 29132 2 x < 2^(k+1) := by
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst x; rw [z1,z2]; decide
  | succ k ih =>
    intro x hx
    rw [Nat.pow_succ] at hx
    have i := ih (x/2) (by omega)
    rw [Nat.pow_succ 2 (k+1)]
    rcases lows x with ⟨_,h⟩ | ⟨_,h⟩
    · rw [s1e h, s2e h]; omega
    · rw [s1o h, s2o h]; omega

private theorem head (k : Nat) : ∀ x < M k, scan 29132 0 x < 2^(k+1) := by
  induction k with
  | zero => intro x hx; simp [M] at hx
  | succ k ih =>
    intro x hx
    rw [M_succ] at hx
    rw [Nat.pow_succ 2 (k+1)]
    rcases lows x with ⟨p,h⟩ | ⟨p,h⟩
    · have p2 := Nat.two_pow_pos k
      have := (body k (x/2) (by unfold M at hx; omega)).1
      rw [s0e h]; omega
    · have := ih (x/2) (by omega)
      rw [s0o h]; omega

/-- Below 2^d only the solid block can leave the d-bit range. -/
theorem one_exit (d x : Nat) (hx : x < M d) : tick 29132 x < 2^d := by
  cases d with
  | zero => simp [M] at hx
  | succ d =>
    rw [M_succ] at hx
    have p2 := Nat.two_pow_pos d
    rw [tick_step hf]
    rcases lows x with ⟨p,h⟩ | ⟨p,h⟩ <;> rw [h]
    · rw [r00.1]; exact (body d (x/2) (by unfold M at hx; omega)).1
    · rw [r01.1]; exact head d (x/2) (by omega)

/-- After one tick, width rounded up to an even number never rises. -/
theorem never_rises (k x : Nat) (h : tick 29132 x < 2^(2*k)) :
    tick 29132 (tick 29132 x) < 2^(2*k) := by
  apply one_exit
  have ne : tick 29132 x ≠ M (2*k) := fun e => by have := no_parent _ _ e; omega
  unfold M at *
  omega

theorem stays (k x : Nat) (h : x < M (2*k)) (t : Nat) :
    run 29132 x t < 2^(2*k) := by
  have both : ∀ t, run 29132 x t < 2^(2*k) ∧ run 29132 x t ≠ M (2*k) := by
    intro t
    induction t with
    | zero => rw [run]; unfold M at *; omega
    | succ t ih =>
      rw [run]
      exact ⟨one_exit _ _ (by unfold M at *; omega),
        fun e => by have := no_parent _ _ e; omega⟩
  exact (both t).1

/-- An n-bit input never exceeds n+2 bits. The earlier bound was 2n. -/
theorem width_bound (n x t : Nat) (hx : x < 2^n) : run 29132 x t < 2^(n+2) := by
  have p := Nat.two_pow_pos n
  by_cases e : n % 2 = 0
  · have := stays (n/2+1) x (by
      unfold M; rw [show 2*(n/2+1) = n+2 by omega, Nat.pow_add]; omega) t
    rwa [show 2*(n/2+1) = n+2 by omega] at this
  · have := stays ((n+1)/2) x (by
      unfold M; rw [show 2*((n+1)/2) = n+1 by omega, Nat.pow_succ]; omega) t
    rw [show 2*((n+1)/2) = n+1 by omega] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

theorem cycles : Cycles 29132 :=
  ⟨hf, fun x => repeat_of_bounded
    ⟨2^(x+2), fun t => Nat.le_of_lt (width_bound x x t Nat.lt_two_pow_self)⟩⟩

end SmallMachineShut
