import SmallMachine40338Wait

/-!
# Permanent three-bit blocks above the base of 40338

A word lists V and W blocks from low to high, above the two-bit base.
Removing V keeps the phase and removing W changes it. The whole word
persists for every later tick. A seed with no four-tick return
acquires words of every length.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

inductive Letter where
  | v | w
  deriving DecidableEq

def digit : Letter → Phase → Nat
  | .v => V
  | .w => W

def shift : Letter → Phase
  | .v => 0
  | .w => 1

/-- Restore one block. Removing it advances the phase by its shift. -/
def lower (a : Letter) (p : Pair) : Pair :=
  let i := p.1 - shift a
  (i, digit a i + 8*p.2)

def stack : List Letter → Pair → Pair
  | [], p => p
  | a::w, p => lower a (stack w p)

/-- The full value, including its base, chosen word and exact high part. -/
def assemble (w : List Letter) (p : Pair) : Nat := pack (stack w p)

theorem digit_info : ∀ a : Letter, ∀ i : Phase,
    0 < digit a i ∧ digit a i < 8 := by
  intro a
  cases a <;> decide

private theorem base_info : ∀ i : Phase, 0 < P i ∧ P i < 4 := by decide

theorem restore_digit (a : Letter) (i : Phase) (u : Nat) :
    lower a (i + shift a, u) = (i, digit a i + 8*u) := by
  have sub : ∀ i j : Phase, i + j - j = i := by decide
  simp only [lower, sub]

theorem extension_iff (p : Pair) : Extension p ↔ ∃ a r, p = lower a r := by
  obtain ⟨i,u⟩ := p
  constructor
  · intro h
    have e : ∃ a, u%8 = digit a i := by
      rcases h with v|w
      · exact ⟨.v,v⟩
      · exact ⟨.w,w⟩
    obtain ⟨a,ha⟩ := e
    refine ⟨a,(i + shift a, u/8),?_⟩
    rw [restore_digit, ← ha, Nat.mod_add_div]
  · rintro ⟨a,⟨j,v⟩,e⟩
    rw [e]
    have hd := digit_info a (j - shift a)
    have red : (digit a (j - shift a) + 8*v)%8 = digit a (j - shift a) := by omega
    cases a
    · exact .inl red
    · exact .inr red

theorem lower_step (a : Letter) (p : Pair) :
    step (lower a p) = lower a (step p) := by
  have z : ∀ i : Phase, i - 0 = i := by decide
  have c1 : ∀ i : Phase, i - 1 + 1 = i := by decide
  have c2 : ∀ i : Phase, i + 1 - 1 = i := by decide
  obtain ⟨i,u⟩ := p
  cases a
  · simp only [step, lower, shift, digit, z, tick_V]
  · simp only [step, lower, shift, digit, tick_W, c1, c2]

private theorem stack_step (w : List Letter) (p : Pair) :
    step (stack w p) = stack w (step p) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [stack, lower_step, ih, stack]

/-- The entire ordered word persists for any number of ticks.
Only the phase and the remainder need to be updated. -/
theorem run_assemble (w : List Letter) (p : Pair) (t : Nat) :
    run 40338 (assemble w p) t = assemble w (steps p t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, steps, assemble, assemble, ← stack_step]
    exact step_pack _

/-- Removing another block is a change of description at the same tick. -/
theorem append_block (w : List Letter) (a : Letter) (p : Pair) :
    assemble w (lower a p) = assemble (w ++ [a]) p := by
  have eq : stack w (lower a p) = stack (w ++ [a]) p := by
    induction w with
    | nil => rfl
    | cons b w ih => rw [stack, ih, List.cons_append, stack]
  exact congrArg pack eq

theorem pack_inj (p r : Pair) (h : pack p = pack r) : p = r := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,v⟩ := r
  change P i + 4*u = P j + 4*v at h
  have := base_info i
  have := base_info j
  have inj : ∀ i j : Phase, P i = P j → i = j := by decide
  exact Prod.ext (inj i j (by omega)) (show u = v by omega)

/-- A word of k blocks has value above k. -/
theorem depth_le (w : List Letter) (p : Pair) : w.length + 1 ≤ assemble w p := by
  have size : 2^w.length ≤ 1 + (stack w p).2 := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have := digit_info a ((stack w p).1 - shift a)
      rw [List.length_cons, Nat.pow_succ, stack, lower]
      dsimp only
      omega
  have := base_info (stack w p).1
  have h : w.length < 2^w.length := Nat.lt_two_pow_self
  unfold assemble pack
  omega

/-- A cut at positive depth d. Longer prefixes also admit this cut. -/
def HasDepth (x d : Nat) : Prop :=
  ∃ w p, w.length + 1 = d ∧ x = assemble w p

/-- A four-tick return somewhere on the orbit. This includes the fixed point zero. -/
def EventuallyFour (x : Nat) : Prop :=
  ∃ t, run 40338 x (t+4) = run 40338 x t

theorem depth_persists {x d : Nat} (h : HasDepth x d) (t : Nat) :
    HasDepth (run 40338 x t) d := by
  obtain ⟨w,p,len,rfl⟩ := h
  exact ⟨w,steps p t,len,run_assemble ..⟩

/-- A single wait on the actual orbit, starting at any specified cut.
The second case appends one symbol to the very same low word. -/
theorem next_block (w : List Letter) (p : Pair) :
    ∃ t ≤ width p.2 + 13,
      run 40338 (assemble w p) (t+4) = run 40338 (assemble w p) t ∨
      ∃ a r, run 40338 (assemble w p) t = assemble (w ++ [a]) r := by
  obtain ⟨t,ht,event,_⟩ := first_event p
  refine ⟨t,ht,?_⟩
  rw [run_assemble, run_assemble, steps_add]
  rcases event with ending|ext
  · left
    rw [ending_returns _ ending]
  · obtain ⟨a,r,e⟩ := (extension_iff _).mp ext
    exact .inr ⟨a,r,by rw [e,append_block]⟩

private theorem start_or_four (x : Nat) :
    EventuallyFour x ∨ ∃ t, HasDepth (run 40338 x t) 1 := by
  by_cases h0 : x = 0
  · subst x
    exact .inl ⟨0,by decide +kernel⟩
  by_cases h3 : x = 3
  · subst x
    exact .inl ⟨1,by decide +kernel⟩
  obtain ⟨t,p,e⟩ := entry h0 h3
  exact .inr ⟨t,[],p,rfl,e⟩

/-- A seed that never returns after four ticks acquires every positive depth. -/
theorem reaches_depth {x : Nat} (never : ¬ EventuallyFour x) (k : Nat) :
    ∃ t, HasDepth (run 40338 x t) (k+1) := by
  induction k with
  | zero => exact (start_or_four x).resolve_left never
  | succ k ih =>
    obtain ⟨s,w,p,len,e⟩ := ih
    obtain ⟨t,_,event⟩ := next_block w p
    rcases event with ret|⟨a,r,more⟩
    · apply False.elim
      apply never
      refine ⟨s+t,?_⟩
      rw [Nat.add_assoc, run_add, run_add 40338 x s t, e]
      exact ret
    · exact ⟨s+t,w ++ [a],r,by simp [len],by rw [run_add,e,more]⟩

/-- Recurrence of one value implies recurrence of the entire tail. -/
theorem repeat_tail {x start period : Nat}
    (same : run 40338 x (start+period) = run 40338 x start) :
    ∀ t ≥ start, run 40338 x (t+period) = run 40338 x t := by
  intro t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show start+k+period = start+period+k by omega, run_add _ _ (start+period),
    same, ← run_add]

end SmallMachine40338
