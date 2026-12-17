import LevelTwoBits
import DepthWidthCap

/-!
# A parity comparison missed by small width-based readers

An all-odd segment starting at 2^s−1 ends at 3^s−1. Its width gain
can be any positive integer. In particular it can be a large common
multiple of all periods through a prescribed state budget.
-/

namespace SmallMachineRank.Depth
open SmallMachineRegular (width)
open SmallMachineU (mersenne_width_input)
open SmallMachineU.EnvelopeLower SmallMachineRank.Heads
open CollatzDescent CollatzRunDescent

def oddEven (x y : ℕ) : Prop :=
  (bits x).take 1 = [true] ∧ (bits y).take 1 = [false]

/-- The first move must read both low bits. State one accepts any suffixes. -/
private def parityReader : Reader 2 where
  init := 0
  final t := t = 1
  move s a b w t := t = 1 ∧ w = false ∧ (s = 0 → a = some true ∧ b = some false)

private theorem consume (l r : List Bool) : Path parityReader 1 l r 0 1 := by
  induction l with
  | nil =>
    induction r with
    | nil => exact .nil _
    | cons b r ih =>
      exact Path.step (D := parityReader) (s := 1) (u := 1)
        (a := none) (b := some b) (w := false) (Or.inr (by simp))
        ⟨rfl, rfl, by simp⟩ ih
  | cons a l ih =>
    exact Path.step (D := parityReader) (s := 1) (u := 1)
      (a := some a) (b := none) (w := false) (Or.inl (by simp))
      ⟨rfl, rfl, by simp⟩ ih

private theorem parity_correct (l r : List Bool) :
    l.take 1 = [true] ∧ r.take 1 = [false] ↔ ∃ v, Accepts parityReader l r v := by
  constructor
  · rintro ⟨hl,hr⟩
    rw [← List.take_append_drop 1 l, ← List.take_append_drop 1 r, hl, hr]
    exact ⟨0, 1, rfl, Path.step (D := parityReader) (s := 0) (u := 1)
      (a := some true) (b := some false) (w := false)
      (Or.inl (by simp)) ⟨rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩ (consume _ _)⟩
  · rintro ⟨v,t,done,p⟩
    cases p with
    | nil => exact False.elim ((show (0 : Fin 2) ≠ 1 by decide) done)
    | step _ edge _ =>
      obtain ⟨rfl,rfl⟩ := edge.2.2 rfl
      exact ⟨rfl,rfl⟩

theorem parity_makes : Makes 2 oddEven := by
  refine ⟨⟨parityReader, fun x y _ _ => parity_correct (bits x) (bits y)⟩, ?_, ?_⟩
  · let rank := fun x => if (bits x).take 1 = [true] then 1 else 0
    apply Subrelation.wf _ (InvImage.wf rank Nat.lt_wfRel.wf)
    rintro y x ⟨_,_,hx,hy⟩
    change rank y < rank x
    simp [rank,hx,hy]
  · rintro x y z _ _ _ ⟨_,hy⟩ ⟨hy',_⟩
    rw [hy] at hy'
    contradiction

private theorem low_bit {x : ℕ} (hx : 0 < x) :
    (bits x).take 1 = [decide (x % 2 = 1)] := by
  unfold bits
  rw [width, ite_eq_right hx.ne', List.ofFn_succ]
  simp [Nat.testBit_zero]

/-- An aligned width gain forces rejection on the all-ones surrogate pair.
The actual endpoint, on the other hand, has low bit zero. -/
private theorem parity_pair {Q s e : ℕ} (hs : 0 < s) (long : 2*Q^2 ≤ s)
    (he : 0 < e) (aligned : ∀ d, 0 < d → d ≤ Q → d ∣ e)
    (wy : width (3^s-1) = s+e) :
    iterate (2^s-1) s = 3^s-1 ∧ oddEven (2^s-1) (3^s-1) ∧
    ∀ R : Rank, R.states ≤ Q → WidthBased R → ¬R.cmp (2^s-1) (3^s-1) := by
  have hx : 0 < 2^s-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hs.ne')
  have hy : 0 < 3^s-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hs.ne' (by decide))
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.mul_one] using iterate_two_pow_mul_sub_one 1 s (by decide)
  · have odd : 3^s % 2 = 1 := by rw [Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    rw [oddEven, unary_bits, low_bit hy, decide_eq_false (by omega)]
    cases s with
    | zero => contradiction
    | succ i => rw [List.replicate_succ]; exact ⟨rfl,rfl⟩
  intro R bound based hit
  have hz : 0 < 2^(s+e)-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have diff : width (2^s-1) ≠ width (3^s-1) := by rw [mersenne_width_input,wy]; omega
  have cmp := based _ _ _ _ hx hy hx hz diff rfl (wy.trans (mersenne_width_input _).symm) hit
  obtain ⟨⟨reader,ok⟩,wf,tr⟩ := R.ok
  exact Tail.rejects_quadratic (p := []) reader ok wf tr
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left bound 2)).trans long) he
    (fun d hd le => aligned d hd (le.trans bound)) hx hz (unary_bits s) (unary_bits (s+e)) cmp

/-- The two-state comparison detects this orbit pair. Replacing the endpoint
by the all-ones word of the same width forces rejection by every width-based
ranking with at most five states. -/
theorem width_blind_pair :
    let x := 2^102-1
    let y := 3^102-1
    CollatzDescent.iterate x 102 = y ∧ 0 < x ∧ 0 < y ∧ width x = 102 ∧ width y = 162 ∧
      oddEven x y ∧ ∀ R : Rank, R.states ≤ 5 → WidthBased R → ¬R.cmp x y := by
  intro x y
  have hx : 0 < x := by decide
  have wx : width x = 102 := mersenne_width_input _
  obtain ⟨hy,wy,_⟩ := edge_bits (x := y) (n := 162) (k := 1) (b := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have aligned (d : ℕ) (hd : 0 < d) (le : d ≤ 5) : d ∣ 60 := by
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨orbit,parity,miss⟩ := parity_pair (s := 102) (Q := 5) (e := 60)
    (by decide) (by decide) (by decide) aligned wy
  exact ⟨orbit,hx,hy,wx,wy,parity,miss⟩

/-- At the first crossing of the lower width threshold, the preceding
power bounds the new power strictly below the upper threshold. -/
private theorem exact_gain {e : ℕ} (he : 0 < e) :
    ∃ s : ℕ, e ≤ s ∧ width (3^s-1) = s+e := by
  have hit : ∃ i : ℕ, 2^(i+e-1) < 3^i := by
    refine ⟨2*e, ?_⟩
    calc
      _ < 2^(3*e) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ 3^(2*e) := by rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  let s := Nat.find hit
  have lo : 2^(s+e-1) < 3^s := Nat.find_spec hit
  have le : e ≤ s := by
    have small : 3^s ≤ 2^(2*s) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lo.trans_le small)
    omega
  have prev : 3^(s-1) ≤ 2^(s-1+e-1) :=
    Nat.le_of_not_gt (Nat.find_min hit (show s-1 < s by omega))
  have hi : 3^s < 2^(s+e) := by
    rw [show s+e = (s-1+e-1)+2 by omega, pow_add,
      show 3^s = 3^(s-1)*3 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    have := Nat.two_pow_pos (s-1+e-1)
    omega
  exact ⟨s,le,(edge_bits (x := 3^s-1) (n := s+e) (k := 1) (b := 0)
    (by decide) (by omega) (Nat.zero_le _) (by simpa using Nat.le_sub_one_of_lt lo)
    ((Nat.sub_le _ _).trans_lt hi) (by rw [pow_zero, Nat.mod_one, Nat.sub_self])).2.1⟩

/-- A single two-state parity rank separates orbit pairs missed by every
width-based rank of a fixed budget, arbitrarily far above any cutoff. -/
theorem parity_separation (Q B : ℕ) :
    ∃ x s : ℕ, B < x ∧ B < s ∧ (∀ i ≤ s, B < iterate x i) ∧
      width x < width (iterate x s) ∧ oddEven x (iterate x s) ∧
      ∀ R : Rank, R.states ≤ Q → WidthBased R → ¬R.cmp x (iterate x s) := by
  let e := Nat.lcmUpto Q * (2*Q^2+B+1)
  have large : 2*Q^2+B+1 ≤ e := Nat.le_mul_of_pos_left _ (Nat.lcmUpto_pos Q)
  have he : 0 < e := by omega
  obtain ⟨s,le,wy⟩ := exact_gain he
  have aligned (d : ℕ) (hd : 0 < d) (bound : d ≤ Q) : d ∣ e :=
    dvd_mul_of_dvd_left (divides_lcm hd bound) _
  obtain ⟨orbit,parity,miss⟩ := parity_pair (s := s) (Q := Q) (e := e)
    (by omega) (by omega) he aligned wy
  have hx : B < 2^s-1 := by have : s < 2^s := Nat.lt_two_pow_self; omega
  refine ⟨2^s-1,s,hx,by omega,?_,?_⟩
  · intro i hi
    apply hx.trans_le
    rw [show 2^s = 2^i*2^(s-i) by rw [← pow_add, Nat.add_sub_of_le hi],
      iterate_two_pow_mul_sub_one _ _ (Nat.two_pow_pos _)]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) _
  rw [orbit, mersenne_width_input, wy]
  exact ⟨by omega,parity,miss⟩

end SmallMachineRank.Depth
