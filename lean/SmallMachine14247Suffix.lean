import SmallMachine14247Boundary

/-!
# Suffixes of the reachable scanner lists for 14247

Claude's suffix argument (MESSAGE_BOARD.md, 22 December 2026, 14:04 UTC).
State lists are in time order, oldest first. Dropping k old states gives
the list for the actual k-th iterate read at the remaining width.
Only the low bits of this iterate matter, including high zero padding.
-/

namespace SmallMachine14247
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

private theorem feed_length (qs : List State) (b : Nat) :
    (feed 14247 qs b).1.length = qs.length := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih => simp only [feed, List.length_cons, ih]

theorem extend_length (qs : List State) (b : Bit) :
    (extend qs b).length = qs.length + 1 := by
  simp only [extend, List.length_append, feed_length, List.length_singleton]

theorem extend_cons (q : State) (qs : List State) (b : Bit) :
    extend (q :: qs) b =
      next 14247 q b :: extend qs (low (out 14247 q b)) := by
  have eq : low b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  simp only [extend, feed, eq, List.cons_append]
  rw [show (low (out 14247 q b)).val = out 14247 q b from
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

theorem start_length (x n : Nat) : (start 14247 x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start_succ, extend_length, ih]

theorem start_mod (x n : Nat) :
    start 14247 (x % 2^n) n = start 14247 x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : start 14247 (x % 2^(n+1)) n = start 14247 x n := by
      rw [← ih (x % 2^(n+1)), Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), ih]
    rw [start_succ, start_succ x, h, Nat.pow_succ, Nat.mod_mul_right_div_self]
    exact congrArg (extend _) (Fin.ext (Nat.mod_mod _ _))

/-- Track the first scanner separately. Its output on the unread tail
is the high part of the first iterate, including the scanner flush. -/
theorem start_cons (x n : Nat) :
    ∃ q, start 14247 x (n+1) = q :: start 14247 (tick 14247 x) n ∧
      scan 14247 q (x / 2^(n+1)) = tick 14247 x / 2^n := by
  induction n with
  | zero =>
    refine ⟨next 14247 0 (low x), ?_, ?_⟩
    · rw [start_succ, Nat.pow_zero, Nat.div_one]
      change [next 14247 0 (low (x%2))] = [next 14247 0 (low x)]
      rw [show low (x%2) = low x from Fin.ext (Nat.mod_mod _ _)]
    · rw [tick_step flushes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  | succ n ih =>
    obtain ⟨q, hq, hs⟩ := ih
    let z := x / 2^(n+1)
    have ho : out 14247 q (low z) < 2 := Nat.mod_lt _ (by decide)
    have step : out 14247 q (low z) + 2 * scan 14247 (next 14247 q (low z)) (z/2)
        = tick 14247 x / 2^n := (scan_step flushes q z).symm.trans hs
    refine ⟨next 14247 q (low z), ?_, ?_⟩
    · have bit : out 14247 q (low z) = tick 14247 x / 2^n % 2 := by omega
      rw [start_succ x (n+1), hq, extend_cons, start_succ (tick 14247 x) n,
          bit, show low (tick 14247 x / 2^n % 2) = low (tick 14247 x / 2^n)
        from Fin.ext (Nat.mod_mod _ _)]
    · rw [show x / 2^(n+1+1) = z/2 by rw [Nat.pow_succ 2 (n+1), ← Nat.div_div_eq_div_mul],
          show tick 14247 x / 2^(n+1) = tick 14247 x / 2^n / 2 by
            rw [Nat.pow_succ 2 n, ← Nat.div_div_eq_div_mul]]
      omega

theorem drop_start (x k m : Nat) :
    (start 14247 x (k+m)).drop k = start 14247 (run 14247 x k) m := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add, List.drop_zero]; rfl
  | succ k ih =>
    obtain ⟨q, e, _⟩ := start_cons x (k+m)
    rw [Nat.succ_add, e, List.drop_succ_cons, ih,
        show run 14247 x (k+1) = run 14247 (tick 14247 x) k by
          rw [Nat.add_comm, run_add]; rfl]

/-- Reachability uses exactly as many input positions as list entries.
The input may have leading zeros. -/
def Reachable (qs : List State) : Prop :=
  ∃ x < 2^qs.length, start 14247 x qs.length = qs

theorem reachable_start (x n : Nat) : Reachable (start 14247 x n) := by
  unfold Reachable
  rw [start_length]
  exact ⟨x % 2^n, Nat.mod_lt _ (Nat.two_pow_pos _), start_mod x n⟩

theorem Reachable.suffix {qs tail : List State} (h : Reachable qs)
    (ht : tail <:+ qs) : Reachable tail := by
  obtain ⟨front, rfl⟩ := ht
  obtain ⟨x, _, hx⟩ := h
  rw [List.length_append] at hx
  have hd := drop_start x front.length tail.length
  rw [hx, List.drop_left] at hd
  exact hd.symm ▸ reachable_start (run 14247 x front.length) tail.length

theorem Reachable.extend_bit {qs : List State} (h : Reachable qs) (b : Bit) :
    Reachable (extend qs b) := by
  obtain ⟨x, hx, e⟩ := h
  let y := x + 2^qs.length * b.val
  have old : start 14247 y qs.length = qs := by
    rw [← start_mod, show y % 2^qs.length = x by
      unfold y; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx], e]
  have bit : low (y / 2^qs.length) = b := by
    unfold y
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt b.isLt)
  have h := reachable_start y (qs.length+1)
  rwa [start_succ, old, bit] at h

/-- Requiring every suffix up to m letters is equivalent to testing
the last m states (or the whole list when it is shorter). -/
def SuffixOK (m : Nat) (qs : List State) : Prop :=
  Reachable (qs.drop (qs.length - m))

theorem Reachable.suffixOK {qs : List State} (h : Reachable qs) (m : Nat) :
    SuffixOK m qs := h.suffix (List.drop_suffix _ _)

/-- This check is preserved under either input extension, even when
the whole list is not known to be reachable. -/
theorem SuffixOK.step {m : Nat} {qs : List State} (h : SuffixOK m qs) (b : Bit) :
    SuffixOK m (extend qs b) := by
  induction qs generalizing b with
  | nil => exact ((reachable_start 0 0).extend_bit b).suffixOK m
  | cons q qs ih =>
    by_cases short : (q :: qs).length ≤ m
    · rw [SuffixOK, Nat.sub_eq_zero_of_le short, List.drop_zero] at h
      exact (h.extend_bit b).suffixOK m
    have ge : m ≤ qs.length := by simp only [List.length_cons] at short; omega
    have sub (t : List State) (a : State) (le : m ≤ t.length) :
        SuffixOK m (a :: t) ↔ SuffixOK m t := by
      simp only [SuffixOK, List.length_cons,
        show t.length + 1 - m = t.length - m + 1 by omega, List.drop_succ_cons]
    rw [sub qs q ge] at h
    rw [extend_cons, sub _ _ (by rw [extend_length]; omega)]
    exact ih h _

end SmallMachine14247
