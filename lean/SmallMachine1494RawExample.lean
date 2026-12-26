import SmallMachine1494RecordTree

/-!
# A strict record at tick 505 on machine 1494

Check only the raw scanner. Its width at the last tick is 580. Every
earlier raw width, plus the number of shifts left, is strictly smaller.
-/

namespace SmallMachine1494RawExample
open SmallMachineSlow SmallMachine1494Top SmallMachine1494RawRecord SmallMachine1494LateRecord
open SmallMachineCopyRaw (A orbit orbit_add hf)
open SmallMachine1494FixedClock (Works)

def seed := 3389809230694728483

/- One kernel reduction per input bit is expensive. Derive and verify a
packed table with one 10-bit entry per byte (8 output bits and 2 state bits). -/
private def bits : Nat → State → Nat → Nat × State
  | 0, q, _ => (0,q)
  | k+1, q, x =>
    let p := bits k (next 1494 q (low x)) (x/2)
    (out 1494 q (low x) + 2*p.1, p.2)

private theorem scan_bits (k : Nat) (q : State) (x : Nat) :
    let p := bits k q (x % 2^k)
    scan 1494 q x = p.1 + 2^k * scan 1494 p.2 (x / 2^k) := by
  induction k generalizing q x with
  | zero => simp [bits]
  | succ k ih =>
    have bit : low (x % 2^(k+1)) = low x := Fin.ext
      (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 1 ≤ k+1 by omega)))
    dsimp only
    rw [scan_step hf, ih, bits, bit, Nat.pow_succ', Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul]
    dsimp only
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private def pack (q : State) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let p := bits 8 q k
    pack q k + (p.1 + 256*p.2.val) * 1024^k

private def lookup (q : State) (b : Nat) : Nat × State :=
  let table := if q = 0 then pack 0 256 else if q = 1 then pack 1 256 else pack 2 256
  let u := table >>> (10*b)
  (u%256, ⟨u/256%4%3, Nat.mod_lt _ (by decide)⟩)

set_option maxHeartbeats 4000000 in
private theorem lookup_ok : ∀ (q : State) (b : Fin 256), lookup q b.val = bits 8 q b.val := by
  decide +kernel

private def fast : Nat → State → Nat → Nat
  | 0, q, x => scan 1494 q x
  | k+1, q, x =>
    if x = 0 then flush 1494 q else
      let p := lookup q (x%256)
      p.1 + 256 * fast k p.2 (x/256)

private theorem fast_eq (k : Nat) (q : State) (x : Nat) : fast k q x = scan 1494 q x := by
  induction k generalizing q x with
  | zero => rfl
  | succ k ih =>
    rw [fast]
    split
    · subst x; exact (scan_zero _ _).symm
    · have e : lookup q (x%256) = bits 8 q (x%256) := lookup_ok q ⟨_, Nat.mod_lt _ (by decide)⟩
      dsimp only
      rw [ih, e]
      exact (scan_bits 8 q x).symm

/- 73 bytes cover every row here. Exceeding that size would merely
switch the remaining high part back to the usual one-bit scanner. -/
private def check (y : Nat) : Nat → Nat → Nat → Bool
  | 0, x, _ => x == y
  | k+1, x, t => decide (width x < 75+t) && check y k (fast 73 0 x) (t+1)

private def Segment (t x k y : Nat) : Prop :=
  orbit x k = y ∧ ∀ i < k, width (orbit x i) < 75+t+i

private theorem sound {t x k y : Nat} (h : check y k x t = true) :
    Segment t x k y := by
  induction k generalizing x t with
  | zero => exact ⟨by simpa [check, orbit] using h, by omega⟩
  | succ k ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq, fast_eq, ← A] at h
    obtain ⟨last, earlier⟩ := ih h.2
    have step (i : Nat) : orbit x (i+1) = orbit (A x) i := by
      rw [Nat.add_comm, orbit_add]
      rfl
    refine ⟨by rw [step, last], ?_⟩
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [step]
      have := earlier i (by omega)
      omega

private theorem join {t x m y n z : Nat} (a : Segment t x m y) (b : Segment (t+m) y n z) :
    Segment t x (m+n) z := by
  refine ⟨by rw [orbit_add, a.1, b.1], ?_⟩
  intro i hi
  by_cases h : i < m
  · exact a.2 i h
  have e := b.2 (i-m) (by omega)
  rw [← a.1, ← orbit_add, Nat.add_sub_of_le (by omega : m ≤ i)] at e
  omega

/- Checkpoints bound peak kernel memory. Each is checked on both sides. -/
set_option Elab.async false
private def r128 := 97042663028278373201773778724511585998032038907934116643
private def r256 := 497316140805788269580469474325757772405244073949853599348458057308332006698891677521058198462665507
private def r384 := 10867170706715293134187122647920207152713003775971685858707891553580415707471900226170146740158182133474272936054178456109668371931249443
private def r505 := 3609063030143151041170772138919691283038757982696696944912042948000440338825548272553220604929742480767651039909690819467718398305441055221190003553143914075985667971927867073

set_option maxHeartbeats 8000000 in
private theorem first : Segment 0 seed 128 r128 := sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
private theorem second : Segment 128 r128 128 r256 := sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
private theorem third : Segment 256 r256 128 r384 := sound (by decide +kernel)
set_option maxHeartbeats 8000000 in
private theorem fourth : Segment 384 r384 121 r505 := sound (by decide +kernel)

private theorem trace : Segment 0 seed 505 r505 :=
  join (join (join first second) third) fourth

theorem final_width : width (orbit seed 505) = 580 := by rw [trace.1]; decide +kernel

theorem raw : RawRecord seed 504 := by
  intro i hi
  rw [show 504+1 = 505 by decide, final_width]
  have := trace.2 i (by omega)
  omega

theorem record : Record (2^505 * seed) 504 := by
  rw [show 505 = 504+1 by decide]
  exact (padded_record_iff (x := seed) (n := 504) (by decide +kernel)).mpr raw

theorem fixed_bound {b : Nat} (works : Works (fun _ => b)) : 505 ≤ b :=
  record.required works

open SmallMachine1494Reserve (envelope envelope_le_iff)

private theorem exact_peak {x n w : Nat} (r : Record x n)
    (last : width (run 1494 x (n+1)) = w+1) : envelope x n = w := by
  have le := (envelope_le_iff x n _).mp (Nat.le_refl _) n (Nat.le_refl _)
  unfold Record at r
  rw [last] at r
  rw [run] at last
  by_cases z : run 1494 x n = 0
  · rw [z, SmallMachine1494Top.zero, width_zero] at last
    omega
  have := dichotomy z
  omega

/-- The raw maximum after compensating for the shifts rises from 74 to 75. -/
theorem peak :
    envelope (2^505 * seed) 504 = 579 ∧ width (run 1494 (2^505 * seed) 505) = 580 := by
  have last : width (run 1494 (2^505 * seed) 505) = 580 := by
    rw [padded_run seed (Nat.le_refl 505), Nat.sub_self, Nat.pow_zero, Nat.one_mul, final_width]
  exact ⟨exact_peak (w := 579) record last, last⟩

/-- All positive tree depths through 505 are occupied. A suffix of a
compensated record is a compensated record from the corresponding raw row. -/
theorem levels (b : Nat) (lt : b < 505) :
    ∃ w : List State, w.length = b+1 ∧ SmallMachine1494RecordTree.Node w := by
  apply (SmallMachine1494RecordTree.level_iff b).mp
  refine ⟨orbit seed (504-b), SmallMachineCopyRaw.orbit_pos (by decide +kernel) _, ?_⟩
  intro i hi
  have h := raw (504-b+i) (by omega)
  rw [← orbit_add, ← orbit_add, show 504-b+(b+1) = 504+1 by omega]
  omega

end SmallMachine1494RawExample
