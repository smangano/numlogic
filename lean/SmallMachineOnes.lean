import SmallMachine321Runs

/-!
# The zero-free words of tables 25902 and 28350

The empty word denotes zero. On nonempty all-ones inputs the first
wire puts both scans into state 1. Each additional pair of ones
emits two ones and returns to state 1. Only the flush differs.
-/

namespace SmallMachineZeroRuns
open SmallMachineSlow SmallMachine321

def ones : Nat → Nat
  | 0 => 0
  | n+1 => 2*ones n + 1

def EvenOnes (x : Nat) : Prop := ∃ k, x = ones (2*k)
def OddOnes (x : Nat) : Prop := ∃ k, x = ones (2*k+1)

theorem ones_eq (n : Nat) : ones n = 2^n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones, ih, Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

theorem zero_run_iff (x : Nat) : longest x = 0 ↔ ∃ n, x = ones n := by
  constructor
  · intro h
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      rw [longest, if_neg hx, trailing, if_neg hx] at h
      split at h
      · omega
      · obtain ⟨n, hn⟩ := ih (x/2) (by omega) (by omega)
        exact ⟨n+1, by rw [ones]; omega⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [ones, longest, if_neg (by omega), trailing, if_neg (by omega),
        if_neg (by omega), show (2*ones n + 1)/2 = ones n by omega, ih]
      rfl

private theorem low_ones (n : Nat) : low (ones (n+1)) = 1 := by
  apply Fin.ext
  change ones (n+1) % 2 = 1
  rw [ones]
  omega

private theorem half_ones (n : Nat) : ones (n+1) / 2 = ones n := by
  rw [ones]
  omega

private theorem add_pair {c n m : Nat} (hc : c = 25902 ∨ c = 28350)
    (h : tick c (ones (n+1)) = ones m) :
    tick c (ones (n+3)) = ones (m+2) := by
  have rows : Flushes c ∧ next c 0 1 = 1 ∧ next c 1 1 = 2 ∧ next c 2 1 = 1 ∧
      out c 1 1 = 1 ∧ out c 2 1 = 1 := by
    rcases hc with rfl|rfl <;> decide +kernel
  obtain ⟨hf, start, first, second, a, b⟩ := rows
  rw [tick_step hf, low_ones, start, half_ones] at h
  rw [tick_step hf, low_ones, start, half_ones, scan_step hf, low_ones, first, a,
    half_ones, scan_step hf, low_ones, second, b, half_ones, h, ones, ones]
  omega

/-- On positive all-ones words each tick rounds the length up to
the nearest even length for 25902 and odd length for 28350. -/
theorem pair_images (k : Nat) :
    tick 25902 (ones (2*k+1)) = ones (2*k+2) ∧
    tick 25902 (ones (2*k+2)) = ones (2*k+2) ∧
    tick 28350 (ones (2*k+1)) = ones (2*k+1) ∧
    tick 28350 (ones (2*k+2)) = ones (2*k+3) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨add_pair (.inl rfl) a, add_pair (.inl rfl) b,
      add_pair (.inr rfl) c, add_pair (.inr rfl) d⟩

theorem even_fixed (x : Nat) (h : EvenOnes x) : tick 25902 x = x := by
  obtain ⟨k,rfl⟩ := h
  cases k with
  | zero => decide +kernel
  | succ k => rw [Nat.mul_succ]; exact (pair_images k).2.1

theorem odd_fixed (x : Nat) (h : x = 0 ∨ OddOnes x) : tick 28350 x = x := by
  rcases h with rfl|⟨k,rfl⟩
  · decide +kernel
  · exact (pair_images k).2.2.1

private theorem lengths (n : Nat) : n = 0 ∨ ∃ k, n = 2*k+1 ∨ n = 2*k+2 := by
  by_cases h : n = 0
  · exact .inl h
  · exact .inr ⟨(n-1)/2, by omega⟩

theorem even_image (n : Nat) : EvenOnes (tick 25902 (ones n)) := by
  rcases lengths n with rfl|⟨k,rfl|rfl⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨k+1, by rw [Nat.mul_succ]; exact (pair_images k).1⟩
  · exact ⟨k+1, by rw [Nat.mul_succ]; exact (pair_images k).2.1⟩

theorem odd_image (n : Nat) : tick 28350 (ones n) = 0 ∨ OddOnes (tick 28350 (ones n)) := by
  rcases lengths n with rfl|⟨k,rfl|rfl⟩
  · exact .inl (by decide +kernel)
  · exact .inr ⟨k, (pair_images k).2.2.1⟩
  · exact .inr ⟨k+1, by rw [Nat.mul_succ]; exact (pair_images k).2.2.2⟩

end SmallMachineZeroRuns
