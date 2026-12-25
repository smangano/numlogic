import SmallMachine1494Prefix
import SmallMachine1494Pattern
import SmallMachine1494Gap

/-!
# Reading a stay on Q from an arbitrary word

In Claude's word convention the first event in column n is at tick 1.
Prefixing A puts back tick 0. A column has never been activated by
time t precisely when every prefix of length at most t scans zero to
zero. The equivalent test via the lengths under Ψ reads no input rows.
The first part of Claude's comparison transfers every stay of length
at least two from real rows to words obeying the gap rule.
-/

namespace SmallMachine1494Stay
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Psi SmallMachine1494Top

def Clear (w : List State) (t k : Nat) : Prop :=
  ∀ j ≤ t, stack 1494 ((raws (0 :: w) k).take j) 0 = 0

/-- On Q, precisely the first peak t fresh columns have seen an event
before tick t. A word may finish without ever activating a column. -/
def WordStay (w : List State) (T : Nat) : Prop :=
  ∀ t ≤ T, ∀ k, Clear w t k ↔ peak t ≤ k

def Rule (w : List State) : Prop :=
  (w.head? = some 1 ∨ w.head? = some 2) ∧ SmallMachine1494Gap.Valid none w

private theorem quiet_iff (v : List State) (t : Nat) :
    (∀ j ≤ t, stack 1494 (v.take j) 0 = 0) ↔
      strip v = [] ∨ (strip v).length + t ≤ v.length := by
  constructor
  · intro h
    have e := stripped_prefix v (min t v.length) (by omega) (fun i hi => h i (by omega))
    by_cases ht : t ≤ v.length
    · exact Or.inr (by omega)
    · exact Or.inl (List.length_eq_zero_iff.mp (by omega))
  · induction v generalizing t with
    | nil => simp [stack]
    | cons a v ih =>
      intro h j hj
      cases j with
      | zero => rfl
      | succ j =>
        by_cases ha : a = 0
        · subst a
          change strip v = [] ∨ (strip v).length + t ≤ v.length + 1 at h
          rw [List.take_succ_cons, stack, scan_zero]
          exact ih j (h.imp_right (by omega)) j (Nat.le_refl j)
        · simp [strip,ha] at h; omega

/-- If a column does activate, the time of its first event is the
untrimmed length minus the length of the trimmed word. -/
theorem clear_iff_orbit (w : List State) (t k : Nat) :
    Clear w t k ↔ orbit (strip w) k = [] ∨
      (orbit (strip w) k).length + t ≤ w.length + 1 + k := by
  rw [Clear, quiet_iff, strip_raws, length_raws]
  rfl

private theorem clear_mono {w : List State} {t s k : Nat}
    (h : Clear w t k) (le : s ≤ t) : Clear w s k :=
  fun i hi => h i (by omega)

private theorem first_event {w : List State} {T : Nat} (h : WordStay w T) (ht : 2 ≤ T) :
    w.head? = some 1 ∨ w.head? = some 2 := by
  have bad : ¬ Clear w 2 0 := fun e => by
    have := (h 2 ht 0).mp e
    rw [peak_two] at this
    omega
  cases w with
  | nil => exact (bad (by rw [clear_iff_orbit]; exact Or.inl rfl)).elim
  | cons a w =>
    by_cases ha : a = 0
    · subst a
      apply False.elim
      apply bad
      rw [clear_iff_orbit]
      right
      change (strip w).length + 2 ≤ w.length + 1 + 1 + 0
      have := length_strip_le w
      omega
    · exact (by decide : ∀ a : State, a ≠ 0 → some a = some 1 ∨ some a = some 2) a ha

/-- The entire initial blank tick is removed from a real column. -/
theorem to_word {x T : Nat} (h : Follows x T) (ht : 2 ≤ T) :
    ∃ w, w.length = width x ∧ Rule w ∧ WordStay w T := by
  let n := width x
  have hn : 2 ≤ n := by
    have e := h 0 (by omega)
    change width (run 1494 x 1) + 2 = n at e
    omega
  have hx : x < 2^n := width_le_iff.mp (Nat.le_refl _)
  obtain ⟨w,hw⟩ : ∃ w, start 1494 x n ++ [0] = 0 :: w := by
    have f := before_probe hx (show 1 ≤ n by omega)
    have low := ((follows_iff x T).mp h 1 (by omega) 0).mpr (by decide) 1 (by decide)
    have small : width (run 1494 x 1) ≤ n-1 := by change _ + 1 ≤ n+0 at low; omega
    rw [Nat.div_eq_of_lt (width_le_iff.mp small)] at f
    cases he : start 1494 x n with
    | nil => exact ⟨[], rfl⟩
    | cons a v =>
      rw [he, List.take_succ_cons, List.take_zero, stack, stack, scan_zero] at f
      have z := (by decide +kernel : ∀ q : State, flush 1494 q = 0 → q = 0) a f
      exact ⟨v ++ [0], by rw [z]; rfl⟩
  have hwlen := congrArg List.length hw
  simp only [List.length_append, length_start, List.length_nil, List.length_cons] at hwlen
  have valid := SmallMachine1494Gap.valid_column x n
  rw [hw] at valid
  have thru (t k : Nat) (le : t ≤ T) (ts : t ≤ n+k) :
      Clear w t k ↔ peak t ≤ k := by
    rw [Clear, ← hw, real_clear hx t k ts]
    exact (follows_iff x T).mp h t le k
  have stay : WordStay w T := by
    intro t le k
    by_cases ts : t ≤ n+k
    · exact thru t k le ts
    · have late := peak_bound t
      have last := peak_bound (n+k)
      exact iff_of_false (fun e => by
        have := (thru (n+k) k (by omega) (by omega)).mp (clear_mono e (by omega))
        omega) (by omega)
  exact ⟨w, by change w.length = n; omega, ⟨first_event stay ht, valid.2⟩, stay⟩

/-- Tick of the first event at the kth new column on Q, starting with
tick one at column zero. Successive differences are the 21 waits. -/
def arrival (k : Nat) : Nat :=
  18*(k/21) + [1,2,2,4,5,5,7,8,8,9,9,11,12,12,13,13,15,16,16,17,17].getD (k%21) 0

def waitQ (k : Nat) : Nat :=
  [1,0,2,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,1,0,2].getD (k%21) 0

private theorem arrival_add (J k : Nat) : arrival (21*J+k) = 18*J + arrival k := by
  rw [arrival, arrival, show (21*J+k)/21 = J+k/21 by omega,
    show (21*J+k)%21 = k%21 by omega]
  omega

theorem arrival_step (k : Nat) : arrival (k+1) = arrival k + waitQ k := by
  have table : ∀ i : Fin 21, arrival (i.val+1) = arrival i.val + waitQ i.val := by decide +kernel
  have a := arrival_add (k/21) (k%21)
  have b := arrival_add (k/21) (k%21+1)
  rw [show 21*(k/21)+k%21 = k by omega] at a
  rw [show 21*(k/21)+(k%21+1) = k+1 by omega] at b
  have e : arrival (k%21+1) = arrival (k%21) + waitQ (k%21) := table ⟨_,by omega⟩
  rw [show waitQ (k%21) = waitQ k by simp [waitQ]] at e
  omega

theorem arrival_iff (t k : Nat) : peak t ≤ k ↔ t ≤ arrival k := by
  have table : ∀ i : Fin 18, ∀ j : Fin 21, peak i.val ≤ 21 ∧ arrival j.val < 18 ∧
      (peak i.val ≤ j.val ↔ i.val ≤ arrival j.val) := by decide +kernel
  have e : peak (t%18) ≤ 21 ∧ arrival (k%21) < 18 ∧
      (peak (t%18) ≤ k%21 ↔ t%18 ≤ arrival (k%21)) := table ⟨_,by omega⟩ ⟨_,by omega⟩
  have a := arrival_add (k/21) (k%21)
  have b := peak_add (t/18) (t%18)
  rw [show 21*(k/21)+k%21 = k by omega] at a
  rw [show 18*(t/18)+t%18 = t by omega] at b
  omega

/-- A version of the word test using only Ψ and the arrival schedule.
For an empty word the column never activates. -/
theorem wordStay_iff (w : List State) (T : Nat) :
    WordStay w T ↔ ∀ t ≤ T, ∀ k,
      (orbit (strip w) k = [] ∨ (orbit (strip w) k).length + t ≤ w.length + 1 + k) ↔
      t ≤ arrival k := by
  simp only [WordStay, clear_iff_orbit, arrival_iff]

/-- A positive width has a rule word even for stays of zero or one tick. -/
theorem lower {x T : Nat} (hx : 0 < width x) (h : Follows x T) :
    ∃ w, w.length = width x ∧ Rule w ∧ WordStay w T := by
  by_cases ht : 2 ≤ T
  · exact to_word h ht
  have blanks (m : Nat) (i : SmallMachine1494Gap.Clock) :
      SmallMachine1494Gap.Valid i (List.replicate m 0) := by
    induction m generalizing i with
    | zero => trivial
    | succ m ih =>
      rw [List.replicate_succ, SmallMachine1494Gap.Valid]
      exact ⟨rfl, ih _⟩
  let w : List State := 1 :: List.replicate (width x - 1) 0
  refine ⟨w, by simp [w]; omega, ⟨Or.inl rfl, ⟨rfl, blanks _ _⟩⟩, ?_⟩
  intro t le k
  have peak0 : peak t = 0 := by
    rcases show t=0 ∨ t=1 by omega with rfl|rfl <;> rfl
  have first (s : Nat) : raws (0 :: w) s = 0 :: raws w s := by
    induction s with
    | zero => rfl
    | succ s ih => rw [raws_succ, ih]; rfl
  refine iff_of_true ?_ (by omega)
  intro j hj
  rw [first]
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · rfl
  · rw [List.take_succ_cons, List.take_zero, stack, scan_zero]; rfl

end SmallMachine1494Stay
