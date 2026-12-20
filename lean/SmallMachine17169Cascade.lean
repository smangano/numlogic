import SmallMachine17169First

/-!
# Reading several two-tick comparisons in parallel

Each cell reads the current number and produces the input for the next
reader. A scan starts when its first bit arrives and discards its first
emission. After the first two bits every further bit reaches the next cell.
-/

namespace SmallMachine17169.Cascade
open SmallMachineSlow SmallMachineGrowth

abbrev Cell := Nat × List State
abbrev Line := List Cell

def startLine (n : Nat) : Line := List.replicate n (0,[])

/-- Complete the two ticks on the unread suffix. -/
def work : List State → Nat → Nat
  | [], x => run 17169 x 2
  | [q], x => tick 17169 (scan 17169 q x)
  | u, x => stack 17169 u x

def accepts : Line → Nat → Bool
  | [], _ => true
  | (q,u)::s, x => first.read q x && accepts s (work u x)

/-- State 5 rejects every continuation, so such lines can be discarded. -/
def step : Line → Nat → Option Line
  | [], _ => some []
  | (q,u)::s, b =>
    let next := first.go q b
    if next = 5 then none
    else if u.length < 2 then some ((next, (feed 17169 (u ++ [0]) b).1)::s)
    else
      let out := feed 17169 u b
      (step s out.2).map (fun t => (next, out.1)::t)

private theorem read_bit (q b x : Nat) (hb : b < 2)
    (h : first.read q (b+2*x) = true) : first.read (first.go q b) x = true := by
  by_cases hz : b+2*x = 0
  · have : b = 0 := by omega
    subst b
    have : x = 0 := by omega
    subst x
    rw [first.read_zero q] at h
    rw [first.read_zero]
    have pad : ∀ i ∈ List.range first.rows.length,
        first.ok i = true → first.ok (first.go i 0) = true := by decide +kernel
    by_cases hi : q < first.rows.length
    · exact pad q (List.mem_range.mpr hi) h
    simp [DFA.ok, DFA.row, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h
  rw [first.read_step q _ (by omega), show (b+2*x)%2 = b by omega,
      show (b+2*x)/2 = x by omega] at h
  exact h

private theorem rejects (x : Nat) : first.read 5 x = false := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x; rw [first.read_zero]; rfl
    have loop : first.go 5 (x%2) = 5 := by unfold DFA.go; split <;> rfl
    rw [first.read_step _ _ (by omega), loop]
    exact ih _ (by omega)

private theorem tick_bit (b x : Nat) (hb : b < 2) :
    tick 17169 (b+2*x) = scan 17169 (next 17169 0 (low b)) x := by
  have hl : low (b+2*x) = low b := Fin.ext (by simp only [low]; omega)
  rw [tick_step (c := 17169) checked.1, hl, show (b+2*x)/2 = x by omega]

private theorem work_start (u : List State) (b x : Nat) (hb : b < 2) (hu : u.length < 2) :
    work u (b+2*x) = work (feed 17169 (u ++ [0]) b).1 x := by
  rcases u with _|⟨q,_|⟨r,u⟩⟩
  · exact congrArg (tick 17169) (tick_bit b x hb)
  · change tick 17169 (stack 17169 [q] (b+2*x)) = _
    rw [stack_step (c := 17169) checked.1, show (b+2*x)%2 = b by omega,
        show (b+2*x)/2 = x by omega]
    exact tick_bit _ _ (feed_bit 17169 [q] b hb)
  · simp at hu; omega

private theorem work_emit (u : List State) (b x : Nat) (hb : b < 2) (hu : ¬ u.length < 2) :
    work u (b+2*x) = (feed 17169 u b).2 + 2 * work (feed 17169 u b).1 x := by
  rcases u with _|⟨q,_|⟨r,u⟩⟩
  · simp at hu
  · simp at hu
  · have h := stack_step (c := 17169) checked.1 (q::r::u) (b+2*x)
    rw [show (b+2*x)%2 = b by omega, show (b+2*x)/2 = x by omega] at h
    exact h

/-- Every accepted input survives its next bit, even when some cells
receive zero above the most significant bit of their input. -/
theorem step_sound (s : Line) (b x : Nat) (hb : b < 2)
    (h : accepts s (b+2*x) = true) : ∃ t, step s b = some t ∧ accepts t x = true := by
  induction s generalizing b x with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons cell s ih =>
    obtain ⟨q,u⟩ := cell
    rw [accepts, Bool.and_eq_true] at h
    have hr := read_bit q b x hb h.1
    have live : first.go q b ≠ 5 := by
      intro eq
      rw [eq,rejects] at hr
      contradiction
    have tail := h.2
    rw [step, if_neg live]
    by_cases hu : u.length < 2
    · rw [if_pos hu]
      rw [work_start u b x hb hu] at tail
      refine ⟨_,rfl,?_⟩
      rw [accepts,hr,tail]; rfl
    rw [if_neg hu]
    rw [work_emit u b x hb hu] at tail
    obtain ⟨t,ht,rest⟩ := ih _ _ (feed_bit 17169 u b hb) tail
    simp only [ht]
    refine ⟨_,rfl,?_⟩
    rw [accepts,hr,rest]; rfl

end SmallMachine17169.Cascade
