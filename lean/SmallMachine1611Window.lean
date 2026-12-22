import SmallMachineRemainder

/-!
# Fixed-width tails for 1611

A window omits d low bits. At each tick the omitted bits supply one
scanner state. All implications below hold for the actual states, even
though the finite checks allow arbitrary states at each tick.
-/

namespace SmallMachine1611
open SmallMachineSlow SmallMachinePump

private theorem skip (q : State) (x d : Nat) :
    ∃ r, scan 1611 q x / 2^d = scan 1611 r (x / 2^d) := by
  induction d generalizing q x with
  | zero => exact ⟨q, by simp⟩
  | succ d ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [scan_step (by decide : Flushes 1611)]
    have h : out 1611 q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [show (out 1611 q (low x) + 2 * scan 1611 (next 1611 q (low x)) (x/2))/2 =
      scan 1611 (next 1611 q (low x)) (x/2) by omega]
    exact ih _ _

theorem project_tick (x d : Nat) :
    ∃ q, tick 1611 x / 2^d = scan 1611 q (x / 2^d) / 2 := by
  obtain ⟨q,e⟩ := skip 0 x d
  exact ⟨q, by rw [tick, ← e, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.mul_comm]⟩

theorem floor_run (x k t : Nat) (hx : 2^k ≤ x) : 2^k ≤ run 1611 x t := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    exact SmallMachineRemainder.width_floor _ (Or.inr (Or.inl rfl)) _ k ih

/-- Any nonescaping orbit which reaches 7 bits has a fixed-width tail.
The index d below is the number of bits under its top seven. -/
theorem plateau (x : Nat) (wide : ∃ i, 64 ≤ run 1611 x i) (h : ¬ Escapes 1611 x) :
    ∃ t d, ∀ j, 64 ≤ run 1611 x (t+j) / 2^d ∧ run 1611 x (t+j) / 2^d < 128 := by
  suffices stop : ∃ k i, 6 ≤ k ∧ 2^k ≤ run 1611 x i ∧
      ∀ j, run 1611 x (i+j) < 2^(k+1) by
    obtain ⟨k,i,hk,lo,hi⟩ := stop
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨i,d,fun j => ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr ?_,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr ?_⟩⟩
    · rw [run_add, show 64 * 2^d = 2^(6+d) by rw [Nat.pow_add]]
      exact floor_run _ _ _ lo
    · rw [show 128 * 2^d = 2^(6+d+1) by
        rw [show 6+d+1 = 7+d by omega, Nat.pow_add]]
      exact hi j
  apply Classical.byContradiction
  intro no
  apply h
  have reaches (k : Nat) : ∃ i, 2^(6+k) ≤ run 1611 x i := by
    induction k with
    | zero => exact wide
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      apply Classical.byContradiction
      intro miss
      exact no ⟨6+k,i,by omega,hi,fun j => Nat.lt_of_not_ge fun hj =>
        miss ⟨i+j,hj⟩⟩
  intro b
  obtain ⟨i,hi⟩ := reaches b
  refine ⟨i,fun s hs => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [run_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by omega : b ≤ 6+b)
    Nat.lt_two_pow_self) (floor_run _ _ _ hi)

/-- The prefix 1001000. Bit positions are counted from the high end. -/
def marker (x : Nat) : Prop := ∃ d : Nat, x / 2^d = 72

/-- No constant-width cycle can avoid 72. These heights strictly decrease
on the other constant-width edges of the 7-bit graph. -/
private def height (w : Nat) : Nat :=
  ([2,2,2,2,2,6,6,6,0,6,4,4,4,4,2,2,2,4,4,4,4,4,4,4,1,1,6,6,6,6,8,8,
    1,1,1,1,1,1,1,1,1,1,5,5,5,5,1,1,7,7,5,5,3,3,5,5,1,1,3,3,3,3,3,3] : List Nat)[w-64]?.getD 0

set_option maxHeartbeats 0
set_option maxRecDepth 6000

private theorem height_step (w : Nat) (lo : 64 ≤ w) (hi : w < 128) (q : State) :
    w = 72 ∨ 128 ≤ scan 1611 q w / 2 ∨ height (scan 1611 q w / 2) < height w := by
  have check : ∀ i : Fin 64, ∀ r : State,
      let v := i.val + 64
      v = 72 ∨ 128 ≤ scan 1611 r v / 2 ∨ height (scan 1611 r v / 2) < height v := by
    decide +kernel
  simpa only [Nat.sub_add_cancel lo] using check ⟨w-64,by omega⟩ q

/-- Keep the cut fixed, including on moves that add a high bit. -/
private theorem four (x d : Nat) (hx : x / 2^d = 72) :
    let v := run 1611 x 4 / 2^d
    v = 66 ∨ v = 72 ∨ (199 ≤ v ∧ v ≤ 245) := by
  have check : ∀ a b c e : State,
      let w₁ := scan 1611 a 72 / 2
      let w₂ := scan 1611 b w₁ / 2
      let w₃ := scan 1611 c w₂ / 2
      let v := scan 1611 e w₃ / 2
      v = 66 ∨ v = 72 ∨ (199 ≤ v ∧ v ≤ 245) := by decide +kernel
  obtain ⟨a,ha⟩ := project_tick x d
  obtain ⟨b,hb⟩ := project_tick (run 1611 x 1) d
  obtain ⟨c,hc⟩ := project_tick (run 1611 x 2) d
  obtain ⟨e,he⟩ := project_tick (run 1611 x 3) d
  change run 1611 x 1 / 2^d = _ at ha
  change run 1611 x 2 / 2^d = _ at hb
  change run 1611 x 3 / 2^d = _ at hc
  change run 1611 x 4 / 2^d = _ at he
  dsimp only
  rw [he,hc,hb,ha,hx]
  exact check a b c e

private theorem after66 (x d : Nat) (hx : x / 2^d = 66) :
    128 ≤ run 1611 x 2 / 2^d := by
  have check : ∀ a b : State, 128 ≤ scan 1611 b (scan 1611 a 66 / 2) / 2 := by
    decide +kernel
  obtain ⟨a,ha⟩ := project_tick x d
  obtain ⟨b,hb⟩ := project_tick (tick 1611 x) d
  rw [show run 1611 x 2 = tick 1611 (tick 1611 x) from rfl,hb,ha,hx]
  exact check a b

/-- If the marker reappears four ticks later it is at the same height.
In particular, adding bits cannot fake one such return. -/
theorem same_cut (x d : Nat) (hx : x / 2^d = 72) (h : marker (run 1611 x 4)) :
    run 1611 x 4 / 2^d = 72 := by
  have bound := four x d hx
  dsimp only at bound
  obtain ⟨e,he⟩ := h
  let y := run 1611 x 4
  change y / 2^e = 72 at he
  rcases Nat.lt_trichotomy e d with lt|eq|gt
  · have hh : y / 2^d ≤ y / 2^(e+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) lt) (Nat.two_pow_pos _)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul,he] at hh
    unfold y at hh
    omega
  · rwa [← eq]
  · by_cases eq : e = d+1
    · rw [eq,Nat.pow_succ, ← Nat.div_div_eq_div_mul] at he
      unfold y at he
      omega
    have hl : y / 2^(d+2) ≥ y / 2^e :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul,he] at hl
    unfold y at hl
    omega

/-- A missed return from 72 forces growth in at most six ticks. -/
theorem missed_return (x d : Nat) (hx : x / 2^d = 72) (miss : ¬ marker (run 1611 x 4)) :
    128 ≤ run 1611 x 6 / 2^d := by
  rcases four x d hx with h | h | h
  · rw [show 6 = 4+2 from rfl,run_add]
    exact after66 _ _ h
  · exact False.elim (miss ⟨d,h⟩)
  · rw [show 6 = 4+2 from rfl,run_add,Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have eq : 128 * 2^d = 2^(7+d) := by rw [Nat.pow_add]
    rw [eq]
    apply floor_run
    rw [← eq]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega)

private theorem first_marker (x d : Nat)
    (flat : ∀ j, 64 ≤ run 1611 x j / 2^d ∧ run 1611 x j / 2^d < 128) :
    ∃ i, run 1611 x i / 2^d = 72 := by
  apply Classical.byContradiction
  intro miss
  have dec (j : Nat) : height (run 1611 x (j+1) / 2^d) < height (run 1611 x j / 2^d) := by
    obtain ⟨q,hq⟩ := project_tick (run 1611 x j) d
    change run 1611 x (j+1) / 2^d = _ at hq
    have h := height_step _ (flat j).1 (flat j).2 q
    rw [← hq] at h
    exact (h.resolve_left (fun h => miss ⟨j,h⟩)).resolve_left (Nat.not_le.mpr (flat (j+1)).2)
  have bound (j : Nat) : height (run 1611 x j / 2^d) + j ≤ height (x / 2^d) := by
    induction j with
    | zero => simp [run]
    | succ j ih => have := dec j; omega
  have := bound (height (x / 2^d) + 1)
  omega

/-- Once seven bits have been reached, escape is equivalent to failure of
every proposed starting time for perpetual four-tick returns of 1001000.
The prefix is tested independently at each time, without knowing the width. -/
theorem escape_iff (x : Nat) (wide : ∃ i, 64 ≤ run 1611 x i) :
    Escapes 1611 x ↔ ∀ t, ∃ n, ¬ marker (run 1611 x (t + 4*n)) := by
  constructor
  · intro esc t
    apply Classical.byContradiction
    intro no
    have phase (n : Nat) : marker (run 1611 x (t + 4*n)) :=
      Classical.byContradiction fun h => no ⟨n,h⟩
    obtain ⟨d,hd⟩ := phase 0
    have fixed (n : Nat) : run 1611 x (t+4*n) / 2^d = 72 := by
      induction n with
      | zero => exact hd
      | succ n ih =>
        have h := phase (n+1)
        rw [Nat.mul_succ, ← Nat.add_assoc, run_add] at h ⊢
        exact same_cut _ _ ih h
    obtain ⟨i,hi⟩ := esc (73*2^d)
    have lt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mp
      (show run 1611 x (t+4*i) / 2^d < 73 by rw [fixed]; decide)
    exact Nat.lt_asymm lt (hi _ (by omega))
  · intro fail
    apply Classical.byContradiction
    intro no
    obtain ⟨t,d,flat⟩ := plateau x wide no
    obtain ⟨i,hi⟩ := first_marker (run 1611 x t) d (by
      intro j; rw [← run_add]; exact flat j)
    rw [← run_add] at hi
    have fixed (n : Nat) : run 1611 x (t+i+4*n) / 2^d = 72 := by
      induction n with
      | zero => exact hi
      | succ n ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, run_add]
        apply same_cut _ _ ih
        apply Classical.byContradiction
        intro miss
        have growth := missed_return _ _ ih miss
        rw [← run_add, show t+i+4*n+6 = t+(i+4*n+6) by omega] at growth
        exact Nat.not_le.mpr (flat _).2 growth
    obtain ⟨n,hn⟩ := fail (t+i)
    exact hn ⟨d,fixed n⟩

end SmallMachine1611
