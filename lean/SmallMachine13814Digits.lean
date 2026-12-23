import SmallMachine13814Phase

/-!
# Permanent digits on 13814

A five-bit cut retains the whole remainder. The state after the cut
fixes the next emitted bit, which supplies the fifth output bit after
the first emission has been discarded.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

def scanner (i : Phase) : State := ⟨q i, (by
  have h : ∀ j : Phase, q j < 3 := by decide
  exact h i)⟩

/-- Both relevant states emit a constant first bit. Starting in B
is equivalent after that emission to toggling the low input bit. -/
theorem raw_G (i : Phase) (u : Nat) :
    scan 13814 (scanner i) u = (scanner i).val + 2 * G i u := by
  have check : ∀ j : Phase, q j / 2 = 0 ∧ ∀ b : Bit,
      out 13814 (scanner j) b = (scanner j).val ∧
      next 13814 (scanner j) b = next 13814 0 (low (b.val ^^^ q j)) := by
    decide +kernel
  have lo : low (u ^^^ q i) = low ((low u).val ^^^ q i) := by
    apply Fin.ext
    change (u ^^^ q i) % 2^1 = ((u % 2^1) ^^^ q i) % 2^1
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_mod]
  obtain ⟨emit,go⟩ := (check i).2 (low u)
  rw [scan_step flushes, emit, go, G, tick_step flushes, lo, Nat.xor_div_two,
      (check i).1, Nat.xor_zero]

private def Matches (a : State) (r s : Nat) (j : Phase) : Prop :=
  r < 32 ∧ after 5 a r = scanner j ∧
    scan 13814 a r % 32 + 32 * (scanner j).val = a.val + 2*s

private theorem through_digit {a : State} {r s : Nat} {j : Phase}
    (h : Matches a r s j) (u : Nat) :
    scan 13814 a (r + 32*u) = a.val + 2 * (s + 32 * G j u) := by
  obtain ⟨hr,ha,hs⟩ := h
  have e := scan_split 5 a r u hr
  change scan 13814 a (r + 32*u) = scan 13814 a r % 32 + 32 * scan 13814 (after 5 a r) u at e
  rw [e,ha,raw_G]
  omega

/-- P fixes the current phase of the undecoded remainder. -/
theorem tick_P (i : Phase) (u : Nat) :
    tick 13814 (P i + 32*u) = P (i+1) + 32 * G i u := by
  have check : ∀ j : Phase, Matches 0 (P j) (P (j+1)) j := by
    unfold Matches
    decide +kernel
  have h := through_digit (check i) u
  rw [← restore] at h
  change 2 * _ = 0 + 2 * _ at h
  omega

/-- V shifts the phase of the remainder by two. -/
theorem tick_V (i : Phase) (u : Nat) :
    G i (V i + 32*u) = V (i+1) + 32 * G (i+2) u := by
  have check : ∀ j : Phase, Matches (scanner j) (V j) (V (j+1)) (j+2) := by
    unfold Matches
    decide +kernel
  have h := through_digit (check i) u
  rw [raw_G] at h
  omega

/-- W shifts the phase of the remainder by three. -/
theorem tick_W (i : Phase) (u : Nat) :
    G i (W i + 32*u) = W (i+1) + 32 * G (i+3) u := by
  have check : ∀ j : Phase, Matches (scanner j) (W j) (W (j+1)) (j+3) := by
    unfold Matches
    decide +kernel
  have h := through_digit (check i) u
  rw [raw_G] at h
  omega

/-- Each exact ending returns to its original phase and value. -/
theorem ending_returns (p : Pair) (h : Ending p) : steps p 6 = p := by
  have check : ∀ i : Phase,
      steps (i,0) 6 = (i,0) ∧ steps (i,1) 6 = (i,1) ∧ steps (i,L i) 6 = (i,L i) := by
    decide +kernel
  obtain ⟨i,u⟩ := p
  change u = 0 ∨ u = 1 ∨ u = L i at h
  rcases h with rfl|rfl|rfl
  · exact (check i).1
  · exact (check i).2.1
  · exact (check i).2.2

end SmallMachine13814.Sync
