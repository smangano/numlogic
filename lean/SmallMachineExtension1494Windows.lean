import SmallMachineExtension1494Powers
import SmallMachineExtension1494Factors

/-!
# Local obstructions to a three-bit tie on 1494

The window tests in Python use full scanner outputs on 0 through 7,
cancellation of a common suffix, and a necessary test modulo 256 on
a disagreement occurring after an arbitrary common prefix.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachineCopyRaw (scan_prefix)

/-- Equality on the eight probes before additional ticks. -/
def Tied (u v : List State) : Prop :=
  ∀ t < 8, stack 1494 u t = stack 1494 v t

theorem agree_iff_tied {n x z : Nat} (hx : x < 2^n) (hz : z < 2^n) :
    Agree n x z 3 ↔ Tied (start 1494 x n) (start 1494 z n) :=
  agree_iff_stack hx hz

theorem cancel_suffix (u v s : List State) :
    Tied (u ++ s) (v ++ s) ↔ Tied u v := by
  unfold Tied
  simp only [stack_append, (stack_injective s).eq_iff]

/-- If the first m letters are distinguished by the eight probes on
the allowed set, any undistinguished pair with the same tail agrees. -/
theorem prefix_test {u v : List State} (m : Nat) (allowed : List State → Prop)
    (distinguish : ∀ a b, allowed a → allowed b → Tied a b → a = b)
    (hu : allowed (u.take m)) (hv : allowed (v.take m))
    (tail : u.drop m = v.drop m) (h : Tied u v) : u = v := by
  have probes : Tied (u.take m) (v.take m) := by
    apply (cancel_suffix _ _ (v.drop m)).mp
    rw [List.take_append_drop, ← tail, List.take_append_drop]
    exact h
  calc
    u = u.take m ++ u.drop m := (List.take_append_drop m u).symm
    _ = v.take m ++ v.drop m := by rw [distinguish _ _ hu hv probes, tail]
    _ = v := List.take_append_drop m v

/-- The interface to the finite prefix check. A single cover at length m
works at all widths n ≥ m, provided the columns agree after position m. -/
theorem prefix_future {m n x z : Nat} (hm : 1 ≤ m) (hn : m ≤ n)
    (R : List State → Prop)
    (base : ∀ a, a < 2^(m-1) → R (start 1494 a (m-1) ++ [0]))
    (closed : ∀ w, R w → ∀ b : Bit, R (feed 1494 w b.val).1)
    (distinguish : ∀ a b, R a → R b → Tied a b → a = b)
    (hx : x < 2^n) (hz : z < 2^n) (h : Agree n x z 3)
    (tail : (start 1494 x n).drop m = (start 1494 z n).drop m) (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) := by
  have mem (a : Nat) : R ((start 1494 a n).take m) := by
    simpa using factor_mem R (i := 0) (n := n) hm (by omega) base closed a
  exact future hx hz (prefix_test m R distinguish (mem x) (mem z) tail
    ((agree_iff_tied hx hz).mp h)) y t

/-! These two prefixes of real columns violate the two-bit shape criterion
when tested in isolation. The complete columns have different endings. -/

def u18 : List State := [1,1,1,0,0,0,0,2,0,2,0,0,0,1,0,2,0,2]
def v18 : List State := [1,1,1,0,0,0,0,2,0,2,0,0,0,0,0,0,1,0]

theorem prefix_obstruction :
    (start 1494 15071647 24).take 18 = u18 ∧
    (start 1494 15004626 24).take 18 = v18 ∧
    (∀ t : Fin 4, stack 1494 u18 t.val = stack 1494 v18 t.val) ∧
    ¬ Shape u18 v18 ∧
    stack 1494 u18 4 ≠ stack 1494 v18 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp [u18, v18, Shape]
  · decide +kernel

/-- A common prefix sends the eight input probes to representatives
of all eight congruence classes modulo eight. -/
theorem hit (p : List State) (r : Fin 8) :
    ∃ t : Fin 8, stack 1494 p t.val % 8 = r.val := by
  induction p with
  | nil => exact ⟨r, Nat.mod_eq_of_lt r.isLt⟩
  | cons q p ih =>
    obtain ⟨u, hu⟩ := ih
    have table : ∀ a : State, ∀ b : Fin 8, ∃ t : Fin 8,
        scan 1494 a t.val % 8 = b.val := by decide +kernel
    obtain ⟨t, ht⟩ := table q u
    refine ⟨t, ?_⟩
    rw [stack, ← hu]
    exact (stack_prefix p 3 _ _).mpr (ht.trans (Nat.mod_eq_of_lt u.isLt).symm)

/-- Necessary finite test for the middle words, regardless of context. -/
def Covers (u v : List State) : Prop :=
  ∀ r : Fin 8, ∃ t : Fin 256, t.val % 8 = r.val ∧
    stack 1494 u t.val % 256 = stack 1494 v t.val % 256

theorem middle_test {p u v s : List State} (h : Tied (p ++ u ++ s) (p ++ v ++ s)) :
    Covers u v := by
  have base := (cancel_suffix _ _ _).mp h
  intro r
  obtain ⟨i, hi⟩ := hit p r
  let x := stack 1494 p i.val
  have e := base _ i.isLt
  rw [stack_append, stack_append] at e
  refine ⟨⟨x % 256, Nat.mod_lt _ (by decide)⟩,
    (Nat.mod_mod_of_dvd x (by decide : 8 ∣ 256)).trans hi, ?_⟩
  have same (w : List State) := (stack_prefix w 8 (x % 256) x).mpr (Nat.mod_mod _ _)
  exact (same u).trans ((congrArg (· % 256) e).trans (same v).symm)

/-! A common prefix need not consist of A's for this repeated-block result. -/

private theorem cycle8 (w : List State)
    (cycle : ∀ r : Fin 8, stack 1494 (blocks w 8) r.val % 8 = r.val)
    (m x : Nat) :
    stack 1494 (blocks w m) x % 8 =
    stack 1494 (blocks w (m%8)) (x%8) % 8 := by
  have add (i j : Nat) : blocks w (i+j) = blocks w i ++ blocks w j := by
    induction i with
    | zero => simp [blocks]
    | succ i ih => rw [Nat.succ_add, blocks, ih, blocks, List.append_assoc]
  have period (y : Nat) : stack 1494 (blocks w 8) y % 8 = y%8 :=
    ((stack_prefix _ 3 y (y%8)).mpr (Nat.mod_mod _ _).symm).trans
      (cycle ⟨y%8, Nat.mod_lt _ (by decide)⟩)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases lt : m < 8
    · rw [Nat.mod_eq_of_lt lt]
      exact (stack_prefix _ 3 _ _).mpr (Nat.mod_mod _ _).symm
    · obtain ⟨k, rfl⟩ : ∃ k, m = k+8 := ⟨m-8, by omega⟩
      rw [add, stack_append, period, Nat.add_mod_right, ih k (by omega)]

theorem shifted_powers_separate (p s : List State) (m : Nat) (hm : m%8 ≠ 0) :
    ¬ Tied (p ++ blocks [2,1,0] m ++ s) (p ++ blocks [0,2,1] m ++ s) := by
  intro h
  obtain ⟨t, ht⟩ := hit p 5
  have e := (cancel_suffix _ _ _).mp h t.val t.isLt
  rw [stack_append, stack_append] at e
  let x := stack 1494 p t.val / 8
  have split : stack 1494 p t.val = 5 + 8*x :=
    (Nat.mod_add_div _ _).symm.trans (congrArg (· + 8*x) ht)
  rw [split, cba_five, acb_five] at e
  have eq : stack 1494 (blocks [1,1,1] m) x % 8 =
      stack 1494 (blocks [0,2,1] m) x % 8 := by omega
  rw [cycle8 [1,1,1] (by decide +kernel), cycle8 [0,2,1] (by decide +kernel)] at eq
  have table : ∀ i r : Fin 8, i.val ≠ 0 →
      stack 1494 (blocks [1,1,1] i.val) r.val % 8 ≠
      stack 1494 (blocks [0,2,1] i.val) r.val % 8 := by decide +kernel
  exact table ⟨m%8, by omega⟩ ⟨x%8, by omega⟩ hm eq

/-! The only pair left by the finite modular screen up to span ten.
The gap rule forces its common prefix to contain only A's, since the
first C positions after that prefix differ by eight. -/

def left10 : List State := [0,0,0,0,0,0,0,0,2,1]
def right10 : List State := [2,1,0,0,0,0,0,0,0,0]
private def A := scan 1494 0

private def sameByte (x : Nat) : Bool :=
  stack 1494 left10 x % 256 == stack 1494 right10 x % 256

set_option maxHeartbeats 0 in
private theorem no_four : ∀ t : Fin 128,
    let x := 2 * t.val + 1
    ¬ (sameByte x ∧ sameByte (A x) ∧ sameByte (A (A x)) ∧ sameByte (A (A (A x)))) := by
  decide +kernel

theorem exceptional (r : Nat) (s : List State) :
    ¬ Tied (List.replicate r 0 ++ left10 ++ s) (List.replicate r 0 ++ right10 ++ s) := by
  intro h
  have base := (cancel_suffix _ _ _).mp h
  let f := stack 1494 (List.replicate r 0)
  have comm (y : Nat) : f (A y) = A (f y) := by
    unfold f
    clear h base f
    induction r generalizing y with
    | zero => rfl
    | succ r ih => rw [List.replicate_succ, stack, stack]; exact ih (A y)
  have odd : f 5 % 2 = 1 := by
    unfold f
    clear h base comm f
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, stack]
      have h5 : scan 1494 0 5 = 3 := by decide +kernel
      rw [h5, (stack_prefix _ 1 3 5).mpr (by decide)]
      exact ih
  let t : Fin 128 := ⟨f 5 % 256 / 2, by omega⟩
  let x := 2*t.val + 1
  have hx : x % 256 = f 5 % 256 := by unfold x t; simp only; omega
  have step {a b : Nat} (e : a%256 = f b%256) :
      A a % 256 = f (A b) % 256 := by
    rw [comm]
    exact (scan_prefix 8 0 _ _).mpr e
  have probe {a b : Nat} (e : a%256 = f b%256) (hb : b < 8) : sameByte a := by
    have he := base b hb
    rw [stack_append, stack_append] at he
    exact beq_iff_eq.mpr (((stack_prefix left10 8 _ _).mpr e).trans
      ((congrArg (· % 256) he).trans ((stack_prefix right10 8 _ _).mpr e).symm))
  exact no_four t ⟨probe hx (by decide), probe (step hx) (by decide +kernel),
    probe (step (step hx)) (by decide +kernel), probe (step (step (step hx))) (by decide +kernel)⟩

end SmallMachine1494.Extensions
