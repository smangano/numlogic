import SmallMachineUCell

/-!
# Convergence once only the even wires can be lit

Pack wire 2i into position i. Two ticks shift that packed word right,
with an extra XOR of the original word exactly when it is odd. The
packed width cannot grow. If m consecutive packed readings are odd,
the first m packed bits must be 1 followed by m−1 zeros. Consequently
a word fitting in m packed bits either equals one or loses a position
within m pairs of ticks.
-/

namespace SmallMachineU

def Sparse (x : Nat) := ∀ i : Nat, x.testBit (2*i+1) = false

variable {x : Nat}

/-- The second tick of a pair always takes the even branch. -/
theorem Sparse.even_next (h : Sparse x) : U x % 2 = 0 := by
  have hz : (U x).testBit 0 = false := by
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · rw [even_U e,Nat.testBit_div_two]
      exact h 0
    rw [odd_low e]
    exact h 0
  rw [Nat.testBit_zero,decide_eq_false_iff_not] at hz
  omega

theorem Sparse.odd_pair (h : Sparse x) (ho : x%2 = 1) (i : Nat) :
    (orbit x 2).testBit (2*i) = (x.testBit (2*(i+1)) ^^ x.testBit (2*i)) := by
  change (U (U x)).testBit _ = _
  rw [even_U h.even_next, Nat.testBit_div_two, odd_cell ho, h i,
    show 2*i+2 = 2*(i+1) by omega]
  simp

theorem Sparse.even_pair (h : Sparse x) (he : x%2 = 0) (i : Nat) :
    (orbit x 2).testBit (2*i) = x.testBit (2*(i+1)) := by
  change (U (U x)).testBit _ = _
  rw [even_U h.even_next,even_U he,Nat.testBit_div_two,Nat.testBit_div_two,
    show 2*i+1+1 = 2*(i+1) by omega]

theorem Sparse.pair (h : Sparse x) : Sparse (orbit x 2) := by
  intro i
  change (U (U x)).testBit _ = _
  rw [even_U h.even_next,Nat.testBit_div_two]
  rcases Nat.mod_two_eq_zero_or_one x with e | e
  · rw [even_U e,Nat.testBit_div_two,show 2*i+1+1+1 = 2*(i+1)+1 by omega,h (i+1)]
  rw [odd_cell e,show 2*i+1+2 = 2*(i+1)+1 by omega,h (i+1),h i]
  simp

/-- Observing j+2 consecutive odd packed words forces wire 2(j+1)
of the initial word to be zero. -/
theorem Sparse.odd_streak (h : Sparse x) (j : Nat)
    (all : ∀ i, i ≤ j+1 → orbit x (2*i) % 2 = 1) :
    x.testBit (2*(j+1)) = false := by
  have ho : x%2 = 1 := all 0 (by omega)
  induction j generalizing x with
  | zero =>
    have next : (orbit x 2).testBit (2*0) = true := by
      change (orbit x 2).testBit 0 = true
      rw [Nat.testBit_zero,decide_eq_true_eq]
      exact all 1 (by omega)
    rw [h.odd_pair ho 0] at next
    have bit : x.testBit (2*0) = true := by
      change x.testBit 0 = true
      rw [Nat.testBit_zero,decide_eq_true_eq]; exact ho
    rw [bit] at next
    simpa using next
  | succ j ih =>
    have earlier := ih h (fun i hi => all i (by omega)) ho
    have later := ih h.pair (fun i hi => by
      rw [← orbit_add,show 2+2*i = 2*(i+1) by omega]
      exact all _ (by omega)) (all 1 (by omega))
    rw [h.odd_pair ho (j+1),earlier] at later
    simpa using later

/-- No lit wire at or above packed index m. -/
def Fits (m x : Nat) := ∀ i, m ≤ i → x.testBit (2*i) = false

theorem fits_of_lt {m : Nat} (hx : x < 2^(2*m)) : Fits m x := by
  intro i hi
  have e := Nat.testBit_mod_two_pow x (2*m) (2*i)
  rw [Nat.mod_eq_of_lt hx, decide_eq_false (by omega), Bool.false_and] at e
  exact e

theorem Sparse.pairs {m : Nat} (h : Sparse x) (hw : Fits m x) (t : Nat) :
    Sparse (orbit x (2*t)) ∧ Fits m (orbit x (2*t)) := by
  induction t with
  | zero => exact ⟨h,hw⟩
  | succ t ih =>
    rw [Nat.mul_succ,orbit_add]
    obtain ⟨hs,fit⟩ := ih
    refine ⟨hs.pair,fun i hi => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (orbit x (2*t)) with e | e
    · rw [hs.even_pair e,fit _ (by omega)]
    rw [hs.odd_pair e,fit _ (by omega),fit _ hi]
    rfl

theorem Sparse.all_odd {m : Nat} (h : Sparse x) (hw : Fits (m+1) x)
    (all : ∀ i, i ≤ m → orbit x (2*i) % 2 = 1) : x = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases zero : i = 0
  · subst i
    rw [Nat.testBit_zero, Nat.testBit_one_zero, decide_eq_true_eq]
    exact all 0 (by omega)
  have right : (1 : Nat).testBit i = false := by
    change (2^0 : Nat).testBit i = false
    rw [Nat.testBit_two_pow,decide_eq_false (by omega)]
  rw [right]
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · let j := i/2-1
    rw [show i = 2*(j+1) by unfold j; omega]
    by_cases high : m+1 ≤ j+1
    · exact hw _ high
    exact h.odd_streak _ (fun t ht => all _ (by omega))
  rw [show i = 2*(i/2)+1 by omega]
  exact h _

theorem Sparse.time {m : Nat} (hx : 0 < x) (h : Sparse x) (hw : Fits m x) :
    ∃ t, t ≤ m*(m+1) ∧ orbit x t = 1 := by
  induction m generalizing x with
  | zero =>
    have zero : x = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have z : (0 : Nat).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp
      rw [z]
      rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [show i = 2*(i/2) by omega]
        exact hw _ (Nat.zero_le _)
      rw [show i = 2*(i/2)+1 by omega]
      exact h _
    omega
  | succ m ih =>
    by_cases even : ∃ i, i ≤ m ∧ orbit x (2*i)%2 = 0
    · obtain ⟨i,hi,he⟩ := even
      obtain ⟨hs,fit⟩ := h.pairs hw i
      have drop : Fits m (orbit (orbit x (2*i)) 2) := by
        intro j hj
        rw [hs.even_pair he]
        exact fit _ (by omega)
      obtain ⟨t,ht,e⟩ := ih (orbit_pos (orbit_pos hx _) _) hs.pair drop
      refine ⟨2*i+2+t,?_,?_⟩
      · rw [show (m+1)*(m+1+1) = m*(m+1)+2*(m+1) by
          rw [Nat.mul_succ (m+1),Nat.succ_mul m (m+1)]; omega]
        omega
      rw [orbit_add,orbit_add x (2*i),e]
    refine ⟨0,Nat.zero_le _,h.all_odd hw ?_⟩
    intro i hi
    exact (Nat.mod_two_eq_zero_or_one _).resolve_left (fun e => even ⟨i,hi,e⟩)

theorem sparse_time {m : Nat} (hx : 0 < x) (h : Sparse x) (small : x < 2^(2*m)) :
    ∃ t, t ≤ m*(m+1) ∧ orbit x t = 1 :=
  h.time hx (fits_of_lt small)

theorem sparse_converges (hx : 0 < x) (h : Sparse x) : Converges x := by
  have small : x < 2^(2*x) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,_,e⟩ := sparse_time hx h small
  exact ⟨t,e⟩

end SmallMachineU
