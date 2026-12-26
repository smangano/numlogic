import SmallMachine1494Stream

/-!
# Returning prefixes force long zero blocks in the decoded rows of 1494

Pad row j with j zeros to restore the positions discarded by the decoder.
A reset after any prescribed finite prefix makes the decoded prefix depend
on only finitely many bits. Thus returns of prefixes in the outer row give
returns of prefixes in every padded row. In particular each row j, even
after removing the padding, has arbitrarily late blocks of j zeros.
-/

namespace SmallMachine1494Recurrent
open SmallMachineSlow SmallMachine1494Loop SmallMachine1494Stream

/-- Each prefix occurs again at arbitrarily large offsets. No gap bound is assumed. -/
def Recurrent (z : Sequence) : Prop :=
  ∀ m t : Nat, ∃ k ≥ t, ∀ i < m, z (k+i) = z i

/-- Restoring the j positions dropped at the left edge gives common coordinates. -/
def pad {α : Type} [Zero α] (j : Nat) (z : Nat → α) (n : Nat) : α :=
  if n < j then 0 else z (n-j)

variable {x : Rows} {q : Labels}

private theorem previous (s : Stream x q) (j n : Nat) :
    phase (pad j (q j) (n+1)) (pad j (x j) (n+1)) = pad j (q j) n := by
  by_cases h : j ≤ n
  · simp only [pad,if_neg (by omega : ¬ n+1 < j),if_neg (by omega : ¬ n < j)]
    rw [show n+1-j = n-j+1 by omega,s.previous]
  by_cases e : j = n+1
  · subst j
    have reset : ∀ (a : State) (b : Bit), a ≠ 1 → undo a b = 0 → phase a b = 0 :=
      by decide +kernel
    simp only [pad,if_pos (by omega : n < n+1),if_neg (by omega : ¬ n+1 < n+1),
      Nat.sub_self]
    exact reset _ _ (s.boundary n) (s.input _ 0)
  simp only [pad, if_pos (by omega : n+1 < j), if_pos (by omega : n < j)]
  rfl

private theorem input (s : Stream x q) (j n : Nat) :
    undo (pad j (q j) n) (pad j (x j) n) = pad (j+1) (x (j+1)) n := by
  by_cases h : n < j
  · simp only [pad,if_pos h,if_pos (by omega : n < j+1)]
    rfl
  simp only [pad,if_neg h,s.input]
  by_cases e : n = j
  · subst n
    simp [enter]
  rw [if_neg (by omega : ¬ n < j+1),show n-j = n-(j+1)+1 by omega,enter]

/-- Agreement up through a reset forces all earlier states to agree. -/
private theorem replay (s : Stream x q) (j k i d : Nat)
    (z : pad j (x j) (i+d+1) = 0)
    (same : ∀ n ≤ i+d+1, pad j (x j) (k+n) = pad j (x j) n) :
    pad j (q j) (k+i) = pad j (q j) i := by
  induction d generalizing i with
  | zero =>
    rw [← previous s j (k+i),← previous s j i,Nat.add_assoc,same _ (by omega),z]
    rfl
  | succ d ih =>
    have e : i+(d+1)+1 = i+1+d+1 := by omega
    rw [e] at z same
    rw [← previous s j (k+i),← previous s j i,Nat.add_assoc,same _ (by omega),
      ih (i+1) z same]

theorem padded_recurrent (s : Stream x q) (r : Recurrent (x 0)) (j : Nat) :
    Recurrent (pad j (x j)) := by
  induction j with
  | zero => simpa [pad] using r
  | succ j ih =>
    intro m t
    obtain ⟨d,z⟩ := s.reset j m
    let u := j + (m+d+1)
    have reset : pad j (x j) u = 0 := by
      simpa [pad,u] using z
    obtain ⟨k,hk,eq⟩ := ih (u+1) t
    refine ⟨k,hk,fun i hi => ?_⟩
    have e : i+(u-i-1)+1 = u := by unfold u; omega
    have h := replay s j k i (u-i-1) (by rw [e,reset])
      (fun n le => eq _ (by omega))
    rw [← input s,← input s,h,eq _ (by unfold u; omega)]

theorem zeros (s : Stream x q) (r : Recurrent (x 0)) (j t : Nat) :
    ∃ k ≥ t, ∀ i < j, x j (k+i) = 0 := by
  obtain ⟨k,hk,eq⟩ := padded_recurrent s r j j (t+j)
  refine ⟨k-j,by omega,fun i hi => ?_⟩
  have h := eq i hi
  rwa [pad,pad,if_pos hi,if_neg (by omega : ¬ k+i < j),
    show k+i-j = k-j+i by omega] at h

end SmallMachine1494Recurrent
