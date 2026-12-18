import SmallMachineUImage

/-!
# Every exhaustion state of U has odd weight on the surviving wires

When n input positions remain, the reference wire is n−1.
The wires at n+1, n+3, ... hold the growing upper word. On odd ticks
the XOR of this word telescopes to the old reference bit. When no
more odd tick is possible before exhaustion, that bit was necessarily on.
-/

namespace SmallMachineU.Image
open SmallMachineRegular

variable {x n s : Nat}

private def dark (x n : Nat) : Prop := ∀ i < n, x.testBit i = false

/-- The last odd update must have a lit reference wire. -/
private theorem last_lit (o : x%2 = 1) (g : Guard x n)
    (d : dark (U x) n) : x.testBit n = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [o]
    | 1 =>
      rw [Guard] at g
      exact g.resolve_right (by simp [o])
    | i+2 =>
      rw [Guard] at g
      rcases g with on | ⟨off,g'⟩
      · exact on
      have prev := ih i (by omega) g' (fun j h => d j (by omega))
      have h := d (i+1) (by omega)
      simpa [odd_cell o,off,prev] using h

/-- Adjacent XORs cancel, leaving only the two boundary wires. -/
private theorem telescope (o : x%2 = 1) (c : Clear x n) (s : Nat) :
    weight (U x / 2^(n+1)) s =
      (x.testBit n ^^ x.testBit (n+2*s)) := by
  induction s with
  | zero => simp [weight]
  | succ s ih =>
    have z : x.testBit (n+2*s+1) = false := by
      rw [show n+2*s+1 = n+1+2*s by omega]; exact c s
    rw [weight,ih,Nat.testBit_div_two_pow,show 2*s+(n+1)=n+2*s+1 by omega,
      odd_cell o,z,show n+2*(s+1)=n+2*s+2 by omega]
    simp only [Bool.not_false,Bool.and_true]
    cases x.testBit n <;> cases x.testBit (n+2*s) <;> cases x.testBit (n+2*s+2) <;> rfl

private theorem run (hx : 0<x) (hw : width (orbit x n) = 2*s)
    (g : Guard x (n-1)) (c : ∀ i, x.testBit (n+2*i) = false)
    (inv : dark x n → weight (x/2^(n+1)) s = true) :
    weight (orbit x n / 2) s = true := by
  induction n generalizing x with
  | zero => exact inv (fun i h => by omega)
  | succ n ih =>
    rw [Nat.add_comm n, orbit_add] at hw ⊢
    change width (orbit (U x) n) = 2*s at hw
    change Guard x n at g
    change Clear x n at c
    apply ih (positive hx) hw
    · cases n with
      | zero => change Guard (U x) 0; rw [Guard]; trivial
      | succ i => exact guard_step i g
    · intro i
      cases n with
      | zero =>
        have sp : Sparse x := fun i => by rw [Nat.add_comm]; exact c i
        cases i with
        | zero => simp [sp.even_next]
        | succ i =>
          have t := sp.pair i
          change (U (U x)).testBit _ = false at t
          rw [even_U sp.even_next,Nat.testBit_div_two] at t
          rw [show 0+2*(i+1)=2*i+1+1 by omega]; exact t
      | succ i => exact clear_step g c _
    · intro d
      rcases Nat.mod_two_eq_zero_or_one x with e | o
      · rw [even_U e,Nat.div_div_eq_div_mul,← Nat.pow_succ']
        apply inv
        intro i h
        cases i with
        | zero => simp [e]
        | succ i =>
          have t := d i (by omega)
          rw [even_U e,Nat.testBit_div_two] at t
          exact t
      · have total := clock (positive hx) n
        rw [hw,width_odd o] at total
        have pos := width_pos.mpr hx
        have off := (top x (width x-1) (by omega)).2 (n+2*s) (by omega)
        rw [telescope o c,last_lit o g d,off]; rfl

theorem upper {s y : Nat} (h : Reached s y) : ∃ z, y = 2*z ∧ Shape s z := by
  obtain ⟨x,hx,rfl,rfl⟩ := h
  have p := width_pos.mpr hx
  generalize eq : width x = w at *
  cases w with
  | zero => omega
  | succ n =>
    have hw := clock hx (n+1)
    rw [eq,Nat.add_comm (n+1) (2*_),Nat.add_right_cancel_iff] at hw
    have a := top x n eq
    have b := run hx hw (lit_guard a.1) (fun i => a.2 _ (by omega))
      (fun d => by have := d n (by omega); simp [a.1] at this)
    have sp : Sparse (orbit x n) := alternating x n eq
    rw [orbit] at hw b ⊢
    have e := sp.even_next
    refine ⟨U (orbit x n)/2,by omega,?_,?_,b⟩
    · rw [← even_U e,width_even (positive (orbit_pos hx n)) e,hw]
    · rw [← even_U e]
      exact sp.pair

end SmallMachineU.Image
