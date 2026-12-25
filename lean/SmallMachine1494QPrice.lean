import SmallMachine1494Sandwich

/-!
# What a price for one complete period on 1494 would prove

The first event is at tick 1. After 21 correct waits the event in
column 21 is at tick 19. The next event cannot be earlier than tick 20.
Thus the guard checks agreement strictly before tick 20. Repeating a
successful block advances the time origin by 18 ticks.
-/

namespace SmallMachine1494QPrice
open SmallMachineSlow SmallMachine1494Psi SmallMachine1494Stay
open SmallMachine1494Gap (Valid Clock)

/-- A complete period of Q starting at the first wait. -/
def Period (w : List State) : Prop := Rule w ∧ WordStay w 20

private def rule (w : List State) : Bool :=
  (w.head? == some 1 || w.head? == some 2) && decide (Valid none w)

private theorem rule_iff (w : List State) : rule w = true ↔ Rule w := by
  simp only [rule, Rule, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem normalized {w : List State} (h : Rule w) : strip w = w := by
  cases w with
  | nil => rfl
  | cons a w =>
    rcases h.1 with e|e <;> simp only [List.head?_cons, Option.some.injEq] at e <;>
      subst a <;> rfl

private def OnTime (w : List State) (k : Nat) : Prop :=
  orbit w k ≠ [] ∧ (orbit w k).length + arrival k = w.length + 1 + k

private def Quiet (w : List State) (k : Nat) : Prop :=
  orbit w k = [] ∨ (orbit w k).length + 20 ≤ w.length + 1 + k

/-- Check the first 22 arrival times, including the initial event,
then check that the next column did not activate too early. -/
def check (w : List State) : Bool :=
  rule w && decide (∀ k : Fin 22, orbit w k.val ≠ [] ∧
    (orbit w k.val).length + arrival k.val = w.length + 1 + k.val) &&
    decide (orbit w 22 = [] ∨ (orbit w 22).length + 20 ≤ w.length + 1 + 22)

private theorem small_arrival (k : Nat) (hk : k < 22) : arrival k < 20 :=
  (by decide +kernel : ∀ i : Fin 22, arrival i.val < 20) ⟨k,hk⟩

private theorem late_arrival (k : Nat) (hk : 22 ≤ k) : 20 ≤ arrival k :=
  (arrival_iff 20 k).mp (by rw [show SmallMachine1494Top.peak 20 = 22 by rfl]; exact hk)

private theorem quiet_after {w : List State} (h : Quiet w 22) (k : Nat) (hk : 22 ≤ k) :
    Quiet w k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction i with
  | zero => exact h
  | succ i ih =>
    let k := 22 + i
    change Quiet w (k+1)
    change Quiet w k at ih
    rw [Quiet, orbit]
    cases ih with
    | inl e => rw [e]; exact Or.inl rfl
    | inr he =>
      have u := length_strip_le (raw (orbit w k))
      rw [length_raw] at u
      unfold psi
      right
      omega

private theorem exact_time {w : List State} (h : Period w) (k : Nat) (hk : k < 22) :
    OnTime w k := by
  have e := (wordStay_iff w 20).mp h.2
  rw [normalized h.1] at e
  have small := small_arrival k hk
  have bound := (e (arrival k) (by omega) k).mpr (Nat.le_refl _)
  have fail := mt (e (arrival k + 1) (by omega) k).mp (by omega)
  exact ⟨fun z => fail (Or.inl z), by
    have b := bound.resolve_left (fun z => fail (Or.inl z))
    have d := fun h => fail (Or.inr h)
    omega⟩

theorem check_iff (w : List State) : check w = true ↔ Period w := by
  simp only [check, Bool.and_eq_true, rule_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hr,early⟩,late⟩
    refine ⟨hr,(wordStay_iff _ _).mpr ?_⟩
    rw [normalized hr]
    intro t ht k
    by_cases hk : k < 22
    · have a : OnTime w k := early ⟨k,hk⟩
      rw [or_iff_right a.1]
      have := a.2
      omega
    · have q := quiet_after (w := w) late k (by omega)
      exact iff_of_true (q.imp_right (by omega)) (Nat.le_trans ht (late_arrival k (by omega)))
  · intro h
    have e := (wordStay_iff w 20).mp h.2
    rw [normalized h.1] at e
    exact ⟨⟨h.1, fun k => exact_time h k.val k.isLt⟩,
      (e 20 (Nat.le_refl _) 22).mpr (late_arrival 22 (Nat.le_refl _))⟩

theorem period_of_check (w : List State) (h : check w = true) : Period w :=
  (check_iff w).mp h

/-- Each successful period adds three letters. -/
theorem Period.length {w : List State} (h : Period w) :
    (orbit w 21).length = w.length + 3 := by
  have e := (exact_time h 21 (by decide)).2
  rw [show arrival 21 = 19 by rfl] at e
  omega

private theorem valid_strip {w : List State} (h : Valid none w) :
    Valid none (strip w) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a
      exact ih h.2
    · rwa [show strip (a :: w) = a :: w by simp [strip,ha]]

private theorem orbit_valid {w : List State} (h : Valid none w) (k : Nat) :
    Valid none (orbit w k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact valid_strip (w := raw (orbit w k)) (SmallMachine1494Gap.valid_raw _ ih)

private theorem strip_head (w : List State) (nz : strip w ≠ []) :
    (strip w).head? = some 1 ∨ (strip w).head? = some 2 := by
  induction w with
  | nil => exact (nz rfl).elim
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a
      exact ih nz
    · rw [show strip (a :: w) = a :: w by simp [strip,ha]]
      exact (by decide : ∀ a : State, a ≠ 0 → some a = some 1 ∨ some a = some 2) a ha

private theorem valid_rule {w : List State} (i : Nat) (hw : Rule w)
    (nz : orbit w (i+1) ≠ []) : Rule (orbit w (i+1)) :=
  ⟨strip_head (raw (orbit w i)) nz, orbit_valid hw.2 (i+1)⟩

theorem Period.next_rule {w : List State} (h : Period w) : Rule (orbit w 21) :=
  valid_rule 20 h.1 (exact_time h 21 (by decide)).1

private theorem orbit_add (w : List State) (s k : Nat) :
    orbit w (s+k) = orbit (orbit w s) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, orbit, ih, orbit]

private theorem arrival_period (k : Nat) : arrival (21+k) = 18 + arrival k := by
  rw [arrival, arrival, show (21+k)/21 = 1+k/21 by omega,
    show (21+k)%21 = k%21 by omega]
  omega

/-- Restart on the new word, keeping the two overlapping ticks. -/
theorem restart_period {w : List State} {T : Nat} (h : Period w)
    (stay : WordStay w T) : WordStay (orbit w 21) (T-18) := by
  apply (wordStay_iff _ _).mpr
  rw [normalized h.next_rule]
  intro t ht k
  have enough : WordStay w (18+t) := by
    intro j hj
    by_cases e : j ≤ T
    · exact stay j e
    · exact h.2 j (by omega)
  have a := (wordStay_iff _ _).mp enough (18+t) (Nat.le_refl _) (21+k)
  rw [normalized h.1, orbit_add, arrival_period, Nat.add_le_add_iff_left] at a
  rw [← a, h.length]
  exact or_congr Iff.rfl (by omega)

/-- Strict descent is needed only on complete, compatible periods.
The constant 19 accounts for the final partial period. -/
theorem duration_of_price (P : List State → Nat)
    (drop : ∀ w, Period w → P (orbit w 21) < P w)
    {w : List State} {T : Nat} (ruleW : Rule w) (stay : WordStay w T) :
    T ≤ 18 * P w + 19 := by
  induction T using Nat.strongRecOn generalizing w with
  | ind T ih =>
    by_cases short : T < 20
    · omega
    have h : Period w := ⟨ruleW, fun t ht => stay t (by omega)⟩
    have prev := ih (T-18) (by omega) h.next_rule (restart_period h stay)
    have := drop w h
    omega

/-- A price of at most linear initial size proves the linear stay
bound for all integers, with no requirement after leaving Q. -/
theorem linear_of_price (P : List State → Nat) (C D : Nat)
    (cap : ∀ w, Rule w → P w ≤ C*w.length+D)
    (drop : ∀ w, Period w → P (orbit w 21) < P w) : LinearRows := by
  apply linear_iff.mpr
  refine ⟨18 * C + (18 * D + 19), ?_⟩
  intro w T hw stay
  have hn : 1 ≤ w.length := by
    cases w with
    | nil => cases hw.1 <;> contradiction
    | cons a w => simp
  have bound := duration_of_price P drop hw stay
  have lim := cap w hw
  have scale := Nat.mul_le_mul_left (18*D+19) hn
  rw [Nat.mul_one] at scale
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end SmallMachine1494QPrice
