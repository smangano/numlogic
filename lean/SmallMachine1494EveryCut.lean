import SmallMachine1494FreeWitness

/-!
# The cost of forgetting every prefix at a positive cut

Claude's observation on the board (27 December, 14:13). A reader with
one state at cut k can replace the low k bits before each tick. Pad a
controlled row with k−1 low zeros to realize its next high quotient.
The output below the cut can then be replaced again.
-/

namespace SmallMachine1494EveryCut
open SmallMachineSlow SmallMachine1494Exchange SmallMachine1494Free
open SmallMachine1494FreeWitness (target reaches width)

variable {k N c y : Nat} {Q : Type} {R : Reader k Q}

/-- All padded k-bit prefixes give the same state. No restriction on the
state type or on the reader at any other cut. -/
def OneState (R : Reader k Q) : Prop :=
  ∀ a, a < 2^k → R.state a = R.state 0

theorem OneState.accepts (one : OneState R) (x : Nat) :
    R.Accepts x ↔ R.finish (R.state 0) (x / 2^k) := by
  rw [Reader.Accepts, one _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- The padding only has to preserve the quotient above the new cut. -/
private theorem padded_tick (m x : Nat) :
    tick 1494 (2^m * x) / 2^(m+1) = tick 1494 x / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have even (z : Nat) : tick 1494 (2*z) = scan 1494 0 z := by
      rw [tick_step (by decide : Flushes 1494),
        show low (2*z) = 0 by apply Fin.ext; simp [low],
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rfl
    rw [Nat.pow_succ' (n := m), Nat.mul_assoc, even, Nat.pow_succ' (n := m+1),
      ← Nat.div_div_eq_div_mul]
    exact ih

private theorem high_path {m x : Nat} {S : Reader (m+1) Q}
    (safeS : S.Safe N c) (one : OneState S) (p : Reach 1 0 1 0 x) :
    S.finish (S.state 0) (x/2) := by
  induction p with
  | refl =>
    simpa using (one.accepts 0).mp (safeS.starts 0 (Nat.two_pow_pos _))
  | @tick z _ ih =>
    have h : S.Accepts (2^m * z) := by
      rw [one.accepts, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      exact ih
    rw [← padded_tick m z]
    exact (one.accepts _).mp (safeS.closed _ h)
  | @swap h _ ih =>
    rw [show (1 + 2^1*h)/2 = (0 + 2^1*h)/2 by omega]
    exact ih
  | @swapBack h _ ih =>
    rw [show (0 + 2^1*h)/2 = (1 + 2^1*h)/2 by omega]
    exact ih

/-- The zero seed suffices, independently of the starting width N. -/
theorem high_accepted (hk : 1 ≤ k) (safeR : R.Safe N c) (one : OneState R)
    (h : High y) : R.Accepts (2^k * y) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ m =>
    rw [one.accepts, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have path := high_path safeR one (from_zero.trans h)
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at path

theorem bounded (hk : 1 ≤ k) (safeR : R.Safe N c) (one : OneState R) :
    Bounded (c-k) := by
  intro y h
  have fits := safeR.bound _ (high_accepted hk safeR one h)
  apply Nat.lt_of_not_ge
  intro large
  have bigger := Nat.mul_le_mul_left (2^k) large
  rw [← Nat.pow_add, Nat.add_sub_of_le safeR.cut] at bigger
  exact Nat.not_lt_of_ge bigger fits

theorem no_one_state (hk : 1 ≤ k) (safeR : R.Safe N c) (growth : Unbounded) :
    ¬ OneState R := by
  intro one
  obtain ⟨x, p, big⟩ := growth (c-k+1)
  have h : High (x/2) := p.choose (by omega)
  have := bounded hk safeR one _ h
  rw [Nat.pow_succ] at big
  omega

/-- When the cut is at the seed width, the minimum extra room for
forgetting the entire low word is independent of that width. -/
theorem exact_slack {d : Nat} (hk : 1 ≤ k) :
    (∃ S : Reader k Unit, S.Safe k (k+d)) ↔ Bounded d := by
  constructor
  · rintro ⟨S,h⟩
    have bd := bounded hk h (fun _ _ => Subsingleton.elim _ _)
    rwa [Nat.add_sub_cancel_left] at bd
  · exact fun h => ⟨reader k, safe h k⟩

/-- The checked row at tick 588 has a 115-bit high part. Thus a reader
with one state at cut k must admit at least k+115 bits. -/
theorem ceiling (hk : 1 ≤ k) (safeR : R.Safe N c) (one : OneState R) :
    k + 115 ≤ c := by
  have h : High (target/2) := reaches.choose (by omega)
  have fits := bounded hk safeR one _ h
  have large : 2^114 ≤ target/2 := by have := width.1; omega
  by_cases small : c-k ≤ 114
  · exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) small) large) fits).elim
  · omega

end SmallMachine1494EveryCut
