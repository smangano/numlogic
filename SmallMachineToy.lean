import SmallMachinePump

/-!
# A three-state analogue of shortcut Collatz

Table 39627 halves the evens. On odd inputs it never exceeds the
shortcut value, and agrees with it on every positive Mersenne number.
Arbitrarily long runs of odd inputs occur. Nevertheless every input
above 1 first descends within six ticks, and all positive inputs reach
the cycle 1, 2.

In order of state number the states are start, copy and B. The six rows
are checked against the shared base-six decoder.
-/

namespace SmallMachineToy
open SmallMachineSlow SmallMachinePump

theorem flushes : Flushes 39627 := by decide

private theorem copy (x : Nat) : scan 39627 1 x = x := by
  have rows : ∀ b, out 39627 1 b = b.val ∧ next 39627 1 b = 1 := by decide
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; rw [scan_zero]; rfl
    rw [scan_step flushes, (rows _).1, (rows _).2, ih (x/2) (by omega)]
    exact Nat.mod_add_div _ _

private theorem read_bit (q : State) (b : Bit) (x : Nat) :
    scan 39627 q (2*x + b.val) =
      out 39627 q b + 2*scan 39627 (next 39627 q b) x := by
  have lo : low (2*x + b.val) = b := by
    apply Fin.ext
    change (2*x+b.val)%2 = b.val
    omega
  rw [scan_step flushes, lo, show (2*x+b.val)/2 = x by omega]

private theorem read0 (q : State) (x : Nat) :
    scan 39627 q (2*x) = out 39627 q 0 + 2*scan 39627 (next 39627 q 0) x :=
  read_bit q 0 x

private theorem read1 (q : State) (x : Nat) :
    scan 39627 q (2*x+1) = out 39627 q 1 + 2*scan 39627 (next 39627 q 1) x :=
  read_bit q 1 x

theorem even (m : Nat) : tick 39627 (2*m) = m := by
  unfold tick
  rw [read0 0 m]
  change (1 + 2*scan 39627 1 m)/2 = m
  rw [copy]
  omega

theorem odd (m : Nat) : tick 39627 (2*m+1) = scan 39627 2 m := by
  unfold tick
  rw [read1 0 m]
  change (0 + 2*scan 39627 2 m)/2 = _
  omega

theorem mod4_three (m : Nat) :
    tick 39627 (4*m+3) = 2*tick 39627 (2*m+1)+1 := by
  rw [show 4*m+3 = 2*(2*m+1)+1 by omega, odd, read1 2 m, odd]
  change 1 + 2*scan 39627 2 m = _
  omega

theorem mod8_one (m : Nat) : tick 39627 (8*m+1) = 4*m+2 := by
  rw [show 8*m+1 = 2*(2*(2*m))+1 by omega, odd, read0 2 (2*m)]
  change 0 + 2*scan 39627 0 (2*m) = _
  rw [read0 0 m]
  change 0 + 2*(1 + 2*scan 39627 1 m) = _
  rw [copy]
  omega

theorem mod8_five (m : Nat) :
    tick 39627 (8*m+5) = 4*tick 39627 (2*m+1) := by
  rw [show 8*m+5 = 2*(2*(2*m+1))+1 by omega, odd, read0 2 (2*m+1)]
  change 0 + 2*scan 39627 0 (2*m+1) = _
  rw [read1 0 m, odd]
  change 0 + 2*(0 + 2*scan 39627 2 m) = _
  omega

/-- Positivity and the shortcut bound hold together by the same recursion. -/
theorem odd_bound (m : Nat) :
    0 < tick 39627 (2*m+1) ∧ tick 39627 (2*m+1) ≤ 3*m+2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases last : m%2 = 1
    · have := ih (m/2) (by omega)
      rw [show 2*m+1 = 4*(m/2)+3 by omega, mod4_three]
      omega
    by_cases lo : m%4 = 0
    · rw [show 2*m+1 = 8*(m/4)+1 by omega, mod8_one]
      omega
    · have := ih (m/4) (by omega)
      rw [show 2*m+1 = 8*(m/4)+5 by omega, mod8_five]
      omega

theorem positive {x : Nat} (hx : 0 < x) : 0 < tick 39627 x := by
  by_cases h : x%2 = 0
  · rw [show x = 2*(x/2) by omega, even]
    omega
  · rw [show x = 2*(x/2)+1 by omega]
    exact (odd_bound _).1

/-! ## Remove one trailing one per odd tick -/

/-- Evolution of the odd factor of x+1 through a run of odd ticks. -/
def H (a : Nat) := tick 39627 (2*a-1)+1

theorem H_one (u : Nat) : H (4*u+1) = 4*u+3 := by
  unfold H
  rw [show 2*(4*u+1)-1 = 8*u+1 by omega, mod8_one]

theorem H_three (u : Nat) :
    H (4*u+3) % 4 = 1 ∧ H (4*u+3) ≤ 3*(4*u+3) := by
  unfold H
  rw [show 2*(4*u+3)-1 = 8*u+5 by omega, mod8_five]
  have := odd_bound u
  omega

theorem H_odd (a : Nat) (ha : a%2 = 1) : H a % 2 = 1 := by
  by_cases h : a%4 = 1
  · rw [show a = 4*(a/4)+1 by omega, H_one]
    omega
  · rw [show a = 4*(a/4)+3 by omega]
    have := H_three (a/4)
    omega

theorem strip (r a : Nat) (ha : 0 < a) :
    tick 39627 (2^(r+1)*a-1) + 1 = 2^r * H a := by
  induction r with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    rfl
  | succ r ih =>
    have p := Nat.mul_pos (Nat.two_pow_pos r) ha
    let m := 2^r*a-1
    have lo : 2^(r+1)*a-1 = 2*m+1 := by
      unfold m
      rw [Nat.pow_succ', Nat.mul_assoc]
      omega
    have hi : 2^(r+1+1)*a-1 = 4*m+3 := by
      rw [Nat.pow_succ', Nat.mul_assoc]
      omega
    have mult : 2^(r+1)*H a = 2*(2^r*H a) := by rw [Nat.pow_succ', Nat.mul_assoc]
    rw [hi, mod4_three, ← lo, mult]
    omega

theorem mersenne (r : Nat) :
    tick 39627 (2^(r+1)-1) = 3*2^r-1 := by
  have e := strip r 1 (by decide)
  rw [Nat.mul_one, show H 1 = 3 from H_one 0] at e
  omega

def evolve (a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => H (evolve a j)

/-- After j odd ticks the remaining power of two multiplies the evolved
odd factor. This simultaneous statement includes its oddness. -/
theorem odd_run (r j a : Nat) (ha : a%2 = 1) :
    run 39627 (2^(r+j)*a-1) j + 1 = 2^r * evolve a j ∧ evolve a j % 2 = 1 := by
  induction j generalizing r with
  | zero =>
    have := Nat.mul_pos (Nat.two_pow_pos r) (by omega : 0 < a)
    change 2^r*a-1+1 = 2^r*a ∧ a%2 = 1
    omega
  | succ j ih =>
    obtain ⟨eq, tag⟩ := ih (r+1)
    rw [show r+(j+1) = r+1+j by omega, run,
      show run 39627 (2^(r+1+j)*a-1) j = 2^(r+1)*evolve a j-1 by omega,
      strip r _ (by omega), evolve]
    exact ⟨rfl, H_odd _ tag⟩

/-! ## Descent within six ticks -/

def Descends (x : Nat) : Prop := ∃ t, 0 < t ∧ t ≤ 6 ∧ run 39627 x t < x

private theorem at_tick (r j a : Nat) (ha : a%2 = 1) (hj : 0 < j) (h6 : j ≤ 6)
    (lt : evolve a j < 2^j*a) : Descends (2^(r+j)*a-1) := by
  refine ⟨j, hj, h6, ?_⟩
  have eq := (odd_run r j a ha).1
  have strict := Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos r)
  rw [Nat.pow_add, Nat.mul_assoc] at eq ⊢
  omega

private theorem mersenne_descent (s : Nat) (hs : 2 ≤ s) : Descends (2^s-1) := by
  by_cases large : 6 ≤ s
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le large
    rw [hr, Nat.add_comm, ← Nat.mul_one (2^(r+6))]
    apply at_tick r 6 1 (by decide) (by decide) (by decide)
    decide +kernel
  have cases : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨4, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide, by decide +kernel⟩

private theorem factor (x : Nat) (hx : 0 < x) : ∃ r a, x = 2^r*a ∧ a%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2 = 1
    · exact ⟨0,x,by simp,h⟩
    obtain ⟨r,a,eq,tag⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨r+1,a,?_,tag⟩
    rw [Nat.pow_succ', Nat.mul_assoc, ← eq]
    omega

theorem descent (x : Nat) (hx : 1 < x) : Descends x := by
  by_cases even_x : x%2 = 0
  · refine ⟨1, by decide, by decide, ?_⟩
    change tick 39627 x < x
    rw [show x = 2*(x/2) by omega, even]
    omega
  obtain ⟨s,a,eq,tag⟩ := factor (x+1) (by omega)
  have hs : 0 < s := by
    by_cases zero : s = 0
    · rw [zero, Nat.pow_zero, Nat.one_mul] at eq
      omega
    · omega
  have form : x = 2^s*a-1 := by omega
  rw [form]
  by_cases one : a = 1
  · rw [one, Nat.mul_one]
    apply mersenne_descent
    by_cases small : s = 1
    · rw [small, Nat.pow_one, one] at eq
      omega
    · omega
  by_cases first : a%4 = 1
  · rw [show s = s-1+1 by omega]
    apply at_tick _ 1 a tag (by decide) (by decide)
    change H a < 2*a
    have rule := H_one (a/4)
    rw [show 4*(a/4)+1 = a by omega] at rule
    omega
  by_cases short : s = 1
  · let u := a/4
    have aeq : a = 4*u+3 := by unfold u; omega
    rw [short, Nat.pow_one, aeq, show 2*(4*u+3)-1 = 8*u+5 by omega]
    refine ⟨2, by decide, by decide, ?_⟩
    change tick 39627 (tick 39627 (8*u+5)) < _
    rw [mod8_five, show 4*tick 39627 (2*u+1) = 2*(2*tick 39627 (2*u+1)) by omega,
      even]
    have := odd_bound u
    omega
  · rw [show s = s-2+2 by omega]
    apply at_tick _ 2 a tag (by decide) (by decide)
    change H (H a) < 4*a
    have h := H_three (a/4)
    rw [show 4*(a/4)+3 = a by omega] at h
    have rule := H_one (H a/4)
    rw [show 4*(H a/4)+1 = H a by omega] at rule
    omega

theorem reaches_one (x : Nat) (hx : 0 < x) : ∃ t, run 39627 x t = 1 := by
  have live (y t : Nat) (hy : 0 < y) : 0 < run 39627 y t := by
    induction t with
    | zero => exact hy
    | succ t ih => exact positive ih
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x = 1
    · exact ⟨0,small⟩
    obtain ⟨j,_,_,lt⟩ := descent x (by omega)
    obtain ⟨k,hk⟩ := ih _ lt (live _ j hx)
    exact ⟨j+k, (run_add _ _ _ _).trans hk⟩

theorem cycle : tick 39627 1 = 2 ∧ tick 39627 2 = 1 :=
  ⟨mod8_one 0, even 1⟩

end SmallMachineToy
