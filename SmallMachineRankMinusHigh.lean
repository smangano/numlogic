import SmallMachineRankHigh
import SmallMachineRankMinusLift
import SmallMachineRankZeros

/-!
# High alignment for the positive 3x−1 map

On inputs H·2^w+1 the first w ticks are odd. Every two such ticks
gain at least one bit while consuming two positions from the block
of zeros before the final one. In a high-aligned comparison, enough
of those zeros eventually face padding and can be repeated.
-/

namespace SmallMachineRank.Minus
open SmallMachineRegular SmallMachineU.EnvelopeLower

private theorem low_one (n : Nat) :
    low_columns 1 (n+1) = true :: List.replicate n false := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [low_columns_next (Nat.one_lt_two_pow (by omega)),ih,List.replicate_succ']
    rfl

/-- Repeat the zero columns before the final 1. The last step of the
scan must still process that 1 after the repeated zero block. -/
theorem pump_trailing_zeros {q : Nat} (D : DFA Bool q) {u H w : Nat}
    (hH : 0 < H) (long : q+1 ≤ w) (gap : width u + q+1 ≤ width (H*2^w+1))
    (acc : D.final (scan D D.init (bits u).reverse (bits (H*2^w+1)).reverse))
    (N : Nat) :
    ∃ W : Nat, N ≤ W ∧ D.final (scan D D.init (bits u).reverse (bits (H*2^W+1)).reverse) := by
  let a := w-(q+1)
  have ha : a+q+1 = w := by unfold a; omega
  rw [width_plus hH (Nat.one_lt_two_pow (by omega))] at gap
  let front := fun i => (bits H).reverse ++ List.replicate (a+i) false
  let f := fun i => scan D D.init (bits u).reverse (front i)
  let g := fun s => D.step s none (some false)
  have short (i) : (bits u).reverse.length ≤ (front i).length := by
    simp only [front,List.length_append,List.length_reverse,bits_length,List.length_replicate]
    omega
  have step (i) : f (i+1) = g (f i) := by
    have eq : front (i+1) = front i ++ [false] := by
      unfold front
      rw [← Nat.add_assoc,List.replicate_succ',List.append_assoc]
    unfold f g
    rw [eq,scan_after_shorter _ _ _ _ _ (short i)]
    rfl
  have finish (i) :
      scan D D.init (bits u).reverse (bits (H*2^(a+i+1)+1)).reverse =
        D.step (f i) none (some true) := by
    rw [bits_plus hH (Nat.one_lt_two_pow (by omega)),low_one,List.reverse_append,
        List.reverse_cons,List.reverse_replicate,← List.append_assoc,
        scan_after_shorter _ _ _ (front i) _ (short i)]
    rfl
  obtain ⟨j,_,le,e⟩ := unary_many f g step N
  refine ⟨a+j+1,by omega,?_⟩
  rw [finish,e,← finish,ha]
  exact acc

private theorem run {H w t : Nat} (le : t ≤ w) :
    Nat.repeat shadow t (H*2^w+1) = 3^t*H*2^(w-t)+1 := by
  have one : mag 1 t = 1 ∧ odds 1 t = t := by
    clear le
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih => rw [mag_succ,odds,ih.1,ih.2]; exact ⟨rfl,rfl⟩
  change mag _ t = _
  rw [lift (by decide) le,one.1,one.2]

private theorem gain {H w d : Nat} (h : 0 < H) (le : 2*d < w) :
    width (H*2^w+1) + d ≤ width (Nat.repeat shadow (2*d) (H*2^w+1)) := by
  have scale : 2^(3*d) ≤ 3^(2*d) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have larger := width_mono (Nat.mul_le_mul_right H scale)
  rw [Nat.mul_comm _ H] at larger
  have shift : width (H*2^(3*d)) = width H + 3*d :=
    width_plus (c:=0) h (Nat.two_pow_pos _)
  rw [run (Nat.le_of_lt le), width_plus h (Nat.one_lt_two_pow (by omega)),
      width_plus (Nat.mul_pos (Nat.pow_pos (by decide)) h) (Nat.one_lt_two_pow (by omega))]
  omega

/-- Reserve q zeros and the final 1 after any delay of at most r ticks. -/
private theorem passage {R : Rel} {H w r B : Nat} (tr : Trans R)
    (delay : DelayedAbove shadow R r B) (q : Nat) (h : 0 < H)
    (hw : High.budget (q+1) r + width B ≤ w) :
    ∃ A v : Nat, 0 < A ∧ q+1 ≤ v ∧ width (H*2^w+1) + q+1 ≤ width (A*2^v+1) ∧
      R (H*2^w+1) (A*2^v+1) := by
  let d := q+1+r+2
  change 2*d+r+(q+1)+width B ≤ w at hw
  have hd : d = q+1+r+2 := rfl
  have rise := gain (w:=w) (d:=d) h (by omega)
  have len := width_plus (w:=w) (c:=1) h (Nat.one_lt_two_pow (by omega))
  obtain ⟨k,hk,less⟩ := segment_above unit tr delay
    (x:=H*2^w+1) (t:=2*d) (by omega) (by omega)
  have tail := width_floor unit (Nat.repeat shadow (2*d) (H*2^w+1)) k
  rw [← repeat_add] at tail
  rw [run (show 2*d+k ≤ w by omega)] at tail less
  exact ⟨3^(2*d+k)*H,w-(2*d+k),Nat.mul_pos (Nat.pow_pos (by decide)) h,by omega,by omega,less⟩

/-- For every cutoff, the positive 3x−1 map defeats high-aligned
well-founded comparisons even with bounded adaptive delays. -/
theorem no_high_delayed {R : Rel} {r B : Nat} (reg : RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : DelayedAbove shadow R r B) : False := by
  obtain ⟨q,D,correct⟩ := reg
  let N := High.budget (q+1) r + width B
  have impossible (x : Nat) :
      ∀ H w : Nat, 0 < H → N ≤ w → x = H*2^w+1 → False := by
    induction x using wf.induction with
    | h x ih =>
      rintro H w h hw rfl
      obtain ⟨A,v,hA,hv,gap,less⟩ := passage tr delay q h hw
      obtain ⟨W,hw',acc⟩ := pump_trailing_zeros D hA hv gap
        ((correct _ _ (by omega) (by omega)).mpr less) N
      exact ih _ ⟨by omega,by omega,(correct _ _ (by omega) (by omega)).mp acc⟩ A W hA hw' rfl
  exact impossible _ 1 N (by decide) (Nat.le_refl _) rfl

end SmallMachineRank.Minus
