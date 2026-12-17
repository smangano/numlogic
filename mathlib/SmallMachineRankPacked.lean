import SmallMachineRankBallotBlocks
import SmallMachineRankBoundedOrbits

/-!
# Realizing independent ballot blocks at controlled widths

Each complete block of m parity positions supplies K safe ticks.
A final partial block of d odd steps supplies d more. The same
construction controls the width of every state used to start a scan.
-/
namespace SmallMachineRank.Entropy
open SmallMachineRegular

theorem packed {m K : ℕ} (hm : 0 < m) (long : m ≤ K) (room : threshold K ≤ m) :
    ∃ A : ℕ, m.choose (threshold K) ≤ m*A ∧
      ∀ cut l d : ℕ, d < m → width cut ≤ l*m+d → ∀ H : ℕ, l*m+d+1 ≤ H → H ≤ l*K+d →
        A^l ≤ (confined cut (l*m+d+1) H (l*(K-m+2)+2*m+2)).card := by
  obtain ⟨A,many,blocks⟩ := ballot_blocks hm long room
  refine ⟨A,many,?_⟩
  intro cut l d hd hc H lo hi
  obtain ⟨W,size,good⟩ := blocks l d hd
  refine size.trans (confined_count hc lo W ?_)
  intro w hw
  obtain ⟨len,cnt,rise,cap⟩ := good w hw
  refine ⟨len,?_,rise,?_⟩
  · rw [cnt,Nat.pow_add]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ?_
    rw [Nat.pow_add,Nat.mul_comm l K,Nat.pow_mul,Nat.mul_comm l (threshold K),Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (threshold_pow K) l)
      (Nat.pow_le_pow_left (by decide) d)
  · intro i h
    rw [← Nat.add_assoc]
    exact cap i h

end SmallMachineRank.Entropy
