import SmallMachine20358Cut

/-!
# Finite checks of the 20358 extension question

Padded width five is the first width at which one extra bit can miss
a later split. At each width through eight, the two stack probes 2
and 3 alone identify the column.
-/

namespace SmallMachine20358
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

theorem one_tied : Agree 5 2 6 1 := by
  have answers : ∀ j : Fin 2, ∀ t : Fin (2^j.val),
      run 20358 (2 + 2^5*t.val) (5+j.val) =
      run 20358 (6 + 2^5*t.val) (5+j.val) := by decide +kernel
  exact fun j hj t ht => answers ⟨j, by omega⟩ ⟨t, ht⟩

/-- At depth two the first split is t = 2, giving seeds 66 and 70. -/
theorem two_split :
    (∀ t : Fin 2, run 20358 (2 + 2^5*t.val) 7 = run 20358 (6 + 2^5*t.val) 7) ∧
    run 20358 (2 + 2^5*2) 7 = 444 ∧
    run 20358 (6 + 2^5*2) 7 = 581 := by decide +kernel

theorem one_insufficient : ¬ Sufficient 1 := by
  intro h
  have e := h 5 2 6 (by decide) (by decide) one_tied 2 2 (by decide) 2 (by decide)
  exact absurd (two_split.2.1.symm.trans (e.trans two_split.2.2)) (by decide)

private def extend (w : List State) (b : Bit) : List State :=
  let r := feed 20358 w b.val
  r.1 ++ [next 20358 0 (low r.2)]

def columns : Nat → List (List State)
  | 0 => [[]]
  | n+1 => ((columns n).flatMap (fun w => [extend w 0, extend w 1])).eraseDups

private theorem covered (x n : Nat) : start 20358 x n ∈ columns n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [columns, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨start 20358 x n, ih, ?_⟩
    change extend (start 20358 x n) (low (x / 2^n)) ∈ _
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (low (x / 2^n)) with h|h <;>
      simp [h]

/-- Combine two consecutive probe answers. We check distinctness on the
actual list, so we need no assumption on the magnitudes of the answers. -/
private def key (b : Nat) (w : List State) : Nat :=
  stack 20358 w b + 65537 * stack 20358 w (b + 1)

private def unique : List Nat → Bool
  | [] => true
  | a::bs => !bs.contains a && unique bs

def check (n b : Nat) : Bool := unique ((columns n).map (key b))

private theorem injective {key : List State → Nat} {u v : List State} {ws : List (List State)}
    (h : unique (ws.map key) = true)
    (hu : u ∈ ws) (hv : v ∈ ws) (e : key u = key v) : u = v := by
  induction ws with
  | nil => simp at hu
  | cons a ws ih =>
    simp only [List.map_cons, unique, Bool.and_eq_true, Bool.not_eq_true'] at h
    have absent : key a ∉ ws.map key := by simpa using h.1
    rcases List.mem_cons.mp hu with rfl|hu <;> rcases List.mem_cons.mp hv with h'|hv
    · exact h'.symm
    · exact (absent (e.symm ▸ List.mem_map_of_mem hv)).elim
    · subst v
      exact (absent (e ▸ List.mem_map_of_mem hu)).elim
    · exact ih h.2 hu hv

theorem checked_columns {n x z b : Nat} (verified : check n b = true)
    (lo : stack 20358 (start 20358 x n) b = stack 20358 (start 20358 z n) b)
    (hi : stack 20358 (start 20358 x n) (b+1) = stack 20358 (start 20358 z n) (b+1)) :
    start 20358 x n = start 20358 z n := by
  apply injective verified (covered x n) (covered z n)
  simp only [key, lo, hi]

private theorem after_check {n x z b k : Nat} (verified : check n b = true)
    (hb : b+1 < 2^k) (hx : x < 2^n) (hz : z < 2^n)
    (agree : Agree n x z k) (y t : Nat) :
    run 20358 (x + 2^n*y) (n+t) = run 20358 (z + 2^n*y) (n+t) := by
  have obs := (agree_iff_stack hx hz).mp agree
  have same := checked_columns verified (obs b (by omega)) (obs (b+1) hb)
  rw [run_add, run_add, start_eq copyFlip.flushes, start_eq copyFlip.flushes,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hz, same]

theorem one_through_four {n x z : Nat} (hn : n ≤ 4)
    (hx : x < 2^n) (hz : z < 2^n) (agree : Agree n x z 1) (y t : Nat) :
    run 20358 (x + 2^n*y) (n+t) = run 20358 (z + 2^n*y) (n+t) := by
  have h : ∀ i : Fin 5, check i.val 0 = true := by decide +kernel
  exact after_check (h ⟨n, by omega⟩) (by decide) hx hz agree y t

set_option maxHeartbeats 0 in
theorem through_eight (n : Nat) (hn : n ≤ 8) : check n 2 = true := by
  have h : ∀ i : Fin 9, check i.val 2 = true := by decide +kernel
  exact h ⟨n, by omega⟩

/-- At each padded starting width through eight, equal answers through
two bits ensure equal rows at *every* later time for *every* high input. -/
theorem two_through_eight {n x z : Nat} (hn : n ≤ 8)
    (hx : x < 2^n) (hz : z < 2^n) (agree : Agree n x z 2) (y t : Nat) :
    run 20358 (x + 2^n*y) (n+t) = run 20358 (z + 2^n*y) (n+t) :=
  after_check (through_eight n hn) (by decide) hx hz agree y t

/-- The smaller set of probes {2,3} already fails at width nine. Probe 0
separates this pair, so it does not refute the full two-bit test. -/
theorem reduced_probes_fail :
    let r := fun x t => stack 20358 (start 20358 x 9) t
    r 184 2 = r 456 2 ∧ r 184 3 = r 456 3 ∧ r 184 0 ≠ r 456 0 := by
  decide +kernel

end SmallMachine20358
