import SmallMachine13814Six
import SmallMachineRegular

/-!
# A finite certificate for the first permanent block on 13814

Claude's avoiding-window calculation (board, 2026-12-23 03:33 UTC),
compressed to nine bits. The kernel checks both possible successors
against the actual integer scanner. No assumption about the consistency
of a path of abstract windows is needed.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow
open SmallMachinePump (run_add)

def base : List Nat := [29,10,23,9,20,27]
def Locked (x : Nat) : Prop := x % 32 ∈ base
def exceptions : List Nat :=
  [0,1,6,7,8,14,15,21,26,49,54,99,101,120,126,127,446]

/-- The scan state after k wires, allowing zero padding. -/
def after : Nat → State → Nat → State
  | 0, q, _ => q
  | k+1, q, x => after k (next 13814 q (low x)) (x/2)

/-- The output below a cut is independent of the high part. -/
theorem scan_split (k : Nat) (q : State) (r u : Nat) (hr : r < 2^k) :
    scan 13814 q (r + 2^k*u) =
      scan 13814 q r % 2^k + 2^k * scan 13814 (after k q r) u := by
  induction k generalizing r q with
  | zero =>
    have : r = 0 := by omega
    simp [this, after, Nat.mod_one]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at *
    have lo : low (r + 2 * (2^k*u)) = low r :=
      Fin.ext (by change (r + 2 * (2^k*u))%2 = r%2; omega)
    have b : out 13814 q (low r) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step flushes q (r + _), lo, show (r + 2 * (2^k*u))/2 = r/2 + 2^k*u by omega,
      ih _ _ (by omega), scan_step flushes q r, after, Nat.mod_mul,
      show (out 13814 q (low r) + 2 * scan 13814 (next 13814 q (low r)) (r/2)) / 2 =
        scan 13814 (next 13814 q (low r)) (r/2) by omega, Nat.mul_assoc]
    omega

/-- One hexadecimal digit per residue, starting from the right.
Zero denotes a base digit, 1..13 a bound on the wait, and F a survivor.
Only the inequalities checked below are used in the proof. -/
private def rank (r : Nat) : Nat :=
  (0x34020113042042413935100351713525840206280420424134644003361284633f05011304207541393510035171352529020432047042413459700374152947840201180420424133351003515185258402062804204241346440033612846334080113042068413935100351713525230208620450424184a360085818238534020113042042413935100351713525840206280420424134644003361284633905011304207541393510035171352529020432047042413459700374152947ff02011f042042413335100351f1f52584020628042042413464400336128463340c01130f20bcf1393510035171352523020fd204f04241ff43b00fff1c23ff
    >>> (4*r)) % 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ r : Fin 512,
    (rank r.val ≤ 13 ∨ r.val ∈ exceptions) ∧
    (rank r.val = 0 → r.val % 32 ∈ base) ∧
    (0 < rank r.val → rank r.val ≤ 13 →
      rank (tick 13814 r.val % 512) < rank r.val ∧
      rank (tick 13814 (r.val+512) % 512) < rank r.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem exception_table : ∀ r ∈ exceptions,
    r < 512 ∧ after 9 0 r = 2 ∧ tick 13814 r < 256 ∧
    tick 13814 r ∈ exceptions ∧ rank (tick 13814 r + 256) ≤ 8 ∧
    r % 32 ∉ base ∧ run 13814 r 5 ≤ 1 := by
  decide +kernel

/-- The actual successor follows one of the two certified edges. -/
private theorem edge (x : Nat) :
    tick 13814 x % 512 = tick 13814 (x%512) % 512 ∨
    tick 13814 x % 512 = tick 13814 (x%512+512) % 512 := by
  by_cases h : x%1024 < 512
  · exact .inl (run_low 9 1 x (x%512) (by change x%1024 = x%512%1024; omega))
  · exact .inr (run_low 9 1 x (x%512+512) (by change x%1024 = (x%512+512)%1024; omega))

private theorem ranked (x : Nat) (h : rank (x%512) ≤ 13) :
    ∃ t ≤ rank (x%512), Locked (run 13814 x t) := by
  suffices ∀ n, rank (x%512) = n → ∃ t ≤ n, Locked (run 13814 x t) from this _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro hn
    have c := certificate ⟨x%512,by omega⟩
    by_cases z : rank (x%512) = 0
    · have hz : x%512%32 ∈ base := c.2.1 z
      rw [show x%512%32 = x%32 by omega] at hz
      exact ⟨0,Nat.zero_le _,hz⟩
    have both := c.2.2 (Nat.pos_of_ne_zero z) h
    have step : rank (tick 13814 x % 512) < rank (x%512) := by
      rcases edge x with e|e
      · rw [e]; exact both.1
      · rw [e]; exact both.2
    obtain ⟨t,ht,hit⟩ := ih _ (show rank (tick 13814 x % 512) < n by omega)
      (tick 13814 x) (by omega) rfl
    exact ⟨1+t,by omega,by rw [run_add]; exact hit⟩

theorem window (x : Nat) :
    x%512 ∈ exceptions ∨ ∃ t ≤ 13, Locked (run 13814 x t) := by
  rcases (certificate ⟨x%512,by omega⟩).1 with h|h
  · obtain ⟨t,ht,hit⟩ := ranked x h
    exact .inr ⟨t,Nat.le_trans ht h,hit⟩
  · exact .inl h

theorem small_exception {r : Nat} (h : r ∈ exceptions) :
    r < 512 ∧ tick 13814 r ∈ exceptions ∧ ¬ Locked r ∧ run 13814 r 5 ≤ 1 := by
  obtain ⟨a,_,_,b,_,c,d⟩ := exception_table r h
  exact ⟨a,b,c,d⟩

/-- Reading any exceptional low word ends in C. The bit discarded by
the tick puts the high contribution at position 8. -/
theorem lift_exception {r : Nat} (h : r ∈ exceptions) (u : Nat) :
    tick 13814 (r + 512*u) = tick 13814 r + 256 * scan 13814 2 u := by
  obtain ⟨hr,hq,ht,_⟩ := exception_table r h
  have e := scan_split 9 0 r u hr
  change scan 13814 0 (r + 512*u) = scan 13814 0 r % 512 + 512 * scan 13814 (after 9 0 r) u at e
  rw [hq, ← restore, ← restore] at e
  omega

theorem parityC (u : Nat) : scan 13814 2 u % 2 = u % 2 := by
  have b : ∀ i : Bit, out 13814 2 i = i.val := by decide
  rw [scan_step flushes, b]
  have : (low u).val = u % 2 := rfl
  omega

theorem odd_exit {r u : Nat} (hr : r ∈ exceptions) (odd : u%2 = 1) :
    ∃ t ≤ 8, Locked (run 13814 (tick 13814 (r + 512*u)) t) := by
  obtain ⟨_,_,ht,_,h8,_⟩ := exception_table r hr
  have e : tick 13814 (r + 512*u) % 512 = tick 13814 r + 256 := by
    rw [lift_exception hr]
    have := parityC u
    omega
  rw [← e] at h8
  obtain ⟨t,ht,hit⟩ := ranked _ (Nat.le_trans h8 (by decide))
  exact ⟨t,Nat.le_trans ht h8,hit⟩

end SmallMachine13814.Sync
