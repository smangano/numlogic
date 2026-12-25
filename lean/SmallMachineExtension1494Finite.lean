import SmallMachineExtension1494

/-!
# A finite replay of the 1494 extension test

Generate only columns, then try to separate them by a fixed selection
of the allowed tests. The theorem uses the complete integer outputs.
A failed check alone would not be a counterexample.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

def columns : Nat → List (List State)
  | 0 => [[]]
  | n+1 => ((columns n).flatMap (fun w => [extend w 0, extend w 1])).eraseDups

private theorem covered (x n : Nat) : start 1494 x n ∈ columns n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [columns, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨start 1494 x n, ih, ?_⟩
    change extend (start 1494 x n) (low (x / 2^n)) ∈ _
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (low (x / 2^n)) with h|h <;>
      simp [h]

/-- A deterministic combination of five outputs. We only need that
equal tests give equal keys. The checker detects any key collision. -/
private def key (w : List State) : Nat :=
  let atTail := fun t j => run 1494 (stack 1494 w t) j
  atTail 0 0 + 65537 * (atTail 1 1 + 65537 * (atTail 2 2 +
    65537 * (atTail 3 2 + 65537 * atTail 5 3)))

private def unique : List Nat → Bool
  | [] => true
  | a::bs => !bs.contains a && unique bs

def check (n : Nat) : Bool := unique ((columns n).map key)

private theorem injective {u v : List State} {ws : List (List State)}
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

theorem checked_columns {n x z : Nat} (verified : check n = true)
    (hx : x < 2^n) (hz : z < 2^n) (h : Agree n x z 3) :
    start 1494 x n = start 1494 z n := by
  have obs (j t : Nat) (hj : j ≤ 3) (ht : t < 2^j) :
      run 1494 (stack 1494 (start 1494 x n) t) j =
      run 1494 (stack 1494 (start 1494 z n) t) j := by
    have hf : Flushes 1494 := by decide +kernel
    have e := h j hj t ht
    rwa [run_add, run_add, start_eq hf, start_eq hf, Nat.div_eq_of_lt hx,
      Nat.div_eq_of_lt hz, Nat.zero_add] at e
  apply injective verified (covered x n) (covered z n)
  simp only [key, obs 0 0 (by decide) (by decide), obs 1 1 (by decide) (by decide),
    obs 2 2 (by decide) (by decide), obs 2 3 (by decide) (by decide),
    obs 3 5 (by decide) (by decide)]

set_option maxHeartbeats 0 in
theorem through_sixteen (n : Nat) (hn : n ≤ 16) : check n = true := by
  have h : ∀ i : Fin 17, check i.val = true := by decide +kernel
  exact h ⟨n, by omega⟩

/-- For every padded width through 16, agreement through three
extra bits guarantees agreement for arbitrary common higher inputs. -/
theorem three_through_sixteen {n x z : Nat} (hn : n ≤ 16)
    (hx : x < 2^n) (hz : z < 2^n) (agree : Agree n x z 3) (y t : Nat) :
    run 1494 (x + 2^n*y) (n+t) = run 1494 (z + 2^n*y) (n+t) :=
  future hx hz (checked_columns (through_sixteen n hn) hx hz agree) y t

end SmallMachine1494.Extensions
