import SmallMachine40338Barrier

/-!
# The 13814 defect potential on the two-phase system of 40338

We count on the canonical binary expansion. The counter starts in the
phase parity. A one toggles the counter, a zero sets it to 1 and costs
its old value. Thus before the first frozen zero the counter agrees
with the physical parity. Compare the input and output counters during
a scan, charging one unit to a head where they disagree.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachine13814 (flushes)
open SmallMachine13814.Sync (after)

private def price (k x : Bit) : Nat := if x = 0 then k.val else 0
private def move (k x : Bit) : Bit := if x = 0 then 1 else 1-k

private def count (k : Bit) (u : Nat) : Nat :=
  if u = 0 then 0 else price k (low u) + count (move k (low u)) (u/2)
termination_by u
decreasing_by omega

/-- Number of defects on the actual remainder, without high padding. -/
def defect (p : Pair) : Nat := count (low p.1.val) p.2

private theorem empty_count (k : Bit) : count k 0 = 0 := by
  rw [count, if_pos rfl]

private theorem count_pos (k : Bit) {u : Nat} (h : 0 < u) :
    count k u = price k (low u) + count (move k (low u)) (u/2) := by
  rw [count, if_neg (by omega)]

/-- Including a wire that might be high padding gives an upper bound. -/
private theorem push_le (k b : Bit) (u : Nat) :
    count k (b.val + 2*u) ≤ price k b + count (move k b) u := by
  by_cases h : b.val + 2*u = 0
  · rw [h, empty_count]
    exact Nat.zero_le _
  · have lo : low (b.val + 2*u) = b := Fin.ext (by simp [low])
    rw [count_pos _ (by omega), lo, show (b.val + 2*u)/2 = u by omega]
    exact Nat.le_refl _

private def debt (l k : Bit) : Nat := if l = k then 0 else 1

/-- The four refined heads are (A,0), (B,0), (B,1) and (C,1). -/
private abbrev ValidHead (s : State) (k : Bit) : Prop :=
  (s = 0 → k = 0) ∧ (s = 2 → k = 1)

private def emission (s : State) (x : Bit) : Bit :=
  ⟨out 13814 s x, Nat.mod_lt _ (by decide)⟩

private theorem local_step : ∀ (s : State) (k l x : Bit), ValidHead s k →
    ValidHead (next 13814 s x) (move k x) ∧
    price l (emission s x) + debt (move l (emission s x)) (move k x) ≤
      debt l k + price k x := by decide +kernel

private theorem terminal : ∀ (s : State) (k l : Bit), ValidHead s k →
    count l (flush 13814 s) ≤ debt l k := by decide +kernel

/-- Lift the bound on the suffix through one wire, retaining any strict gain. -/
private theorem lift_gain {s : State} {k l : Bit} {u gain : Nat}
    (head : ValidHead s k) (pos : 0 < u)
    (tail : count (move l (emission s (low u))) (scan 13814 (next 13814 s (low u)) (u/2))
        + gain ≤ debt (move l (emission s (low u))) (move k (low u))
        + count (move k (low u)) (u/2)) :
    count l (scan 13814 s u) + gain ≤ debt l k + count k u := by
  have hw := (local_step s k l (low u) head).2
  have hp := push_le l (emission s (low u)) (scan 13814 (next 13814 s (low u)) (u/2))
  rw [scan_step flushes, count_pos k pos]
  simp only [emission] at *
  omega

private theorem count_scan (s : State) (k l : Bit) (u : Nat) (head : ValidHead s k) :
    count l (scan 13814 s u) ≤ debt l k + count k u := by
  induction u using Nat.strongRecOn generalizing s k l with
  | ind u ih =>
    by_cases h : u = 0
    · rw [h, scan_zero, empty_count, Nat.add_zero]
      exact terminal s k l head
    · apply lift_gain (gain := 0) head (by omega)
      exact ih (u/2) (by omega) _ _ _ (local_step s k l (low u) head).1

private theorem initial_head : ∀ i : Phase, ValidHead (scanner i) (low i.val) := by decide

/-- The discarded output has zero cost and changes the counter to the
next phase. This lets us treat even a barrier at wire zero inside the scan. -/
private theorem step_count (p : Pair) :
    defect (step p) = count (low p.1.val) (scan 13814 (scanner p.1) p.2) := by
  have check : ∀ i : Phase, (scanner i).val < 2 ∧
      price (low i.val) (low (scanner i).val) = 0 ∧
      move (low i.val) (low (scanner i).val) = low (i+1).val := by decide
  obtain ⟨hs,hc,hm⟩ := check p.1
  rw [raw_G]
  change count (low (p.1+1).val) (G p.1 p.2) = _
  by_cases h : (scanner p.1).val + 2 * G p.1 p.2 = 0
  · rw [h, show G p.1 p.2 = 0 by omega, empty_count, empty_count]
  · have lo : low ((scanner p.1).val + 2*G p.1 p.2) = low (scanner p.1).val :=
      Fin.ext (by change (_ + 2*_)%2 = _%2; omega)
    rw [count_pos (low p.1.val) (show 0 < (scanner p.1).val + 2 * G p.1 p.2 by omega),
      lo, hc, hm, Nat.zero_add, show ((scanner p.1).val + 2*G p.1 p.2)/2 = G p.1 p.2 by omega]

theorem defect_step (p : Pair) : defect (step p) ≤ defect p := by
  rw [step_count]
  have h := count_scan _ _ (low p.1.val) p.2 (initial_head p.1)
  simpa [debt, defect] using h

/-- Two explicit zero wires at a frozen B head become 1 then 0,
leaving a C head. A positive suffix makes both input costs real. -/
private theorem double_zero (l : Bit) (u : Nat) (hu : 0 < u)
    (h0 : low u = 0) (h1 : low (u/2) = 0) :
    count l (scan 13814 1 u) + 2 ≤ debt l 1 + count 1 u := by
  have hpos : 0 < u/2 := by
    have he : u%2 = 0 := congrArg Fin.val h0
    omega
  rw [scan_step flushes, h0, show next 13814 1 0 = 2 by decide,
    scan_step flushes 2, h1, count_pos 1 hu, h0, show move 1 0 = 1 by decide,
    count_pos 1 hpos, h1]
  let w := scan 13814 2 (u/2/2)
  change count l (1 + 2*(0 + 2*w)) + 2 ≤ debt l 1 + (1 + (1 + count 1 (u/2/2)))
  have p₁ : count l (1 + 2*(0 + 2*w)) ≤ 0 + count (move l 1) (0 + 2*w) :=
    push_le l 1 (0 + 2*w)
  have p₂ : count (move l 1) (0 + 2*w) ≤ debt l 1 + count 1 w := by
    have h := push_le (move l 1) 0 w
    rw [(show ∀ j : Bit, price (move j 1) 0 = debt j 1 by decide) l] at h
    exact h
  have p₃ : count 1 w ≤ 0 + count 1 (u/2/2) := count_scan 2 1 1 _ (by decide)
  omega

/-- The data for an E event, reindexed to the unread suffix. -/
private def DropEvent (s : State) (k : Bit) (u b : Nat) : Prop :=
  (k.val+b)%2 = 1 ∧ low (u / 2^b) = 0 ∧
  (∀ j < b, (k.val+j)%2 = 1 → low (u / 2^j) = 1) ∧
  after b s u = 1 ∧ 0 < u / 2^b ∧ low (u / 2^(b+1)) = 0

private theorem event_tail {s : State} {k : Bit} {u b : Nat}
    (ev : DropEvent s k u (b+1)) :
    DropEvent (next 13814 s (low u)) (move k (low u)) (u/2) b := by
  obtain ⟨hf,hz,prior,hs,hw,hz'⟩ := ev
  have noHit : k.val = 1 → low u = 1 := by
    intro h
    simpa using prior 0 (by omega) (by omega)
  have toggle := (show ∀ x y : Bit, (x.val = 1 → y = 1) →
    (move x y).val + x.val = 1 by decide) k (low u) noHit
  have div (j : Nat) : u/2/2^j = u/2^(j+1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
  refine ⟨by omega, by rw [div]; exact hz, ?_, hs, by rw [div]; exact hw, by rw [div]; exact hz'⟩
  intro j hj hf'
  rw [div]
  exact prior (j+1) (by omega) (by omega)

private theorem scan_event (s : State) (k l : Bit) (u b : Nat)
    (head : ValidHead s k) (ev : DropEvent s k u b) :
    count l (scan 13814 s u) + 2 ≤ debt l k + count k u := by
  induction b generalizing s k l u with
  | zero =>
    obtain ⟨hf,hz,_,hs,hw,hz'⟩ := ev
    have hk : k = 1 := Fin.ext (by change k.val = 1; omega)
    change s = 1 at hs
    subst k s
    exact double_zero l u (by simpa using hw) (by simpa using hz) hz'
  | succ b ih =>
    have hp : 0 < u := Nat.lt_of_lt_of_le ev.2.2.2.2.1 (Nat.div_le_self _ _)
    apply lift_gain head hp
    exact ih _ _ _ _ (local_step s k l (low u) head).1 (event_tail ev)

/-- The E event destroys at least two defects, including when the
barrier is the very first wire and its output is discarded. -/
theorem defect_E_two {p : Pair} {b : Nat} (hb : Barrier p b) (arr : atCell p b = 1)
    (wall : Wall p b) (z : wire p (b+1) = 0) : defect (step p) + 2 ≤ defect p := by
  have ev : DropEvent (scanner p.1) (low p.1.val) p.2 b := by
    obtain ⟨hf,h0,prior⟩ := hb
    unfold Frozen at hf prior
    refine ⟨?_, h0, ?_, arr, wall, z⟩
    · change (p.1.val%2 + b)%2 = 1
      omega
    · intro j hj h
      change (p.1.val%2 + j)%2 = 1 at h
      exact prior j hj (by omega)
  rw [step_count]
  have h := scan_event _ _ (low p.1.val) _ _ (initial_head p.1) ev
  simpa [debt, defect] using h

theorem defect_E {p : Pair} {b : Nat} (hb : Barrier p b) (arr : atCell p b = 1)
    (wall : Wall p b) (z : wire p (b+1) = 0) : defect (step p) < defect p := by
  have := defect_E_two hb arr wall z
  omega

/-- Count exactly n low wires (with padding), returning the final state. -/
private def prefixCost : Nat → Bit → Nat → Nat × Bit
  | 0, k, _ => (0,k)
  | n+1, k, r =>
    let tail := prefixCost n (move k (low r)) (r/2)
    (price k (low r) + tail.1, tail.2)

private theorem count_split (n : Nat) (k : Bit) (r u : Nat) (hr : r < 2^n) (hu : 0 < u) :
    count k (r + 2^n*u) = (prefixCost n k r).1 + count (prefixCost n k r).2 u := by
  induction n generalizing k r with
  | zero =>
    have : r = 0 := by omega
    simp [this, prefixCost]
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at *
    have pos : 0 < 2^n*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have lo : low (r + 2 * (2^n*u)) = low r :=
      Fin.ext (by change (r + 2 * (2^n*u))%2 = r%2; omega)
    rw [count_pos _ (by omega), lo, show (r + 2 * (2^n*u))/2 = r/2 + 2^n*u by omega,
      ih _ _ (by omega), prefixCost, Nat.add_assoc]

/-- The four phase-indexed blocks are checked twice. When the upper
part vanishes we count the bare digit, omitting all high padding. -/
private theorem block_cost : ∀ (a : Letter) (i : Phase),
    let k := low (i - shift a).val
    let d := digit a (i - shift a)
    let w := match a with | .v => 1 | .w => 0
    d < 8 ∧ prefixCost 3 k d = (w, low i.val) ∧ count k d = w := by
  intro a
  cases a <;> decide +kernel

private theorem defect_lower (a : Letter) (p : Pair) :
    defect (lower a p) = defect p + (match a with | .v => 1 | .w => 0) := by
  obtain ⟨i,u⟩ := p
  obtain ⟨hd,hp,hb⟩ := block_cost a i
  change count (low (i-shift a).val) (digit a (i-shift a) + 2^3*u) =
    count (low i.val) u + _
  by_cases h : u = 0
  · rw [h, Nat.mul_zero, Nat.add_zero, hb, empty_count, Nat.zero_add]
  · rw [count_split 3 _ _ _ hd (by omega), hp, Nat.add_comm]

theorem defect_v (p : Pair) : defect (lower .v p) = defect p + 1 :=
  defect_lower .v p

theorem defect_w (p : Pair) : defect (lower .w p) = defect p :=
  defect_lower .w p

end SmallMachine40338
