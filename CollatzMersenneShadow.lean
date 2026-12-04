import CollatzRunDescent

/-!
# Incompatible bounded shadows for a normalized Mersenne pair

If `z` is `-1` modulo `2^(h+3)`, then its first `h` shortcut-Collatz
iterates shadow the 2-adic fixed point `-1`, and are consequently `7`
modulo eight.  The companion `9*z-1` shadows the negative three-cycle

`-10 -> -5 -> -7 -> -10`,

whose residues modulo eight are `6, 3, 1`.  The two trajectories therefore
cannot meet at any pair of independently chosen clocks bounded by `h`.
-/

namespace CollatzMersenneShadow

open CollatzDescent CollatzRunDescent

/-- A displacement divisible by `2^(t+3)` remains divisible by eight after
`t` shortcut steps. -/
private theorem iterate_add_pow_mul_mod_eight (a q t : Nat) :
    iterate (a + 2^(t+3)*q) t % 8 = iterate a t % 8 := by
  have split : 2^(t+3)*q = 2^t*(8*q) := by
    rw [Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  rw [split, iterate_add_pow_mul]
  have multiple : 3^oddCount a t*(8*q) = 8*(3^oddCount a t*q) := by ac_rfl
  rw [multiple, Nat.add_mul_mod_self_left]

/-- The positive all-ones representative retains residue `-1` modulo eight
for every clock inside the stated padding budget. -/
private theorem minus_one_shadow_mod_eight (h q i : Nat) (positive : 0 < q)
    (bounded : i ≤ h) :
    iterate (2^(h+3)*q-1) i % 8 = 7 := by
  let p := 2^(h-i)*q
  have ppos : 0 < p := by
    exact Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have input : 2^(h+3)*q-1 = 2^i*(8*p)-1 := by
    dsimp [p]
    congr 1
    rw [show h+3 = i+(3+(h-i)) by omega, Nat.pow_add, Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  rw [input, iterate_two_pow_mul_sub_one (8*p) i (by omega)]
  have endpoint : 3^i*(8*p)-1 = 7+8*(3^i*p-1) := by
    have pos : 0 < 3^i*p := Nat.mul_pos (Nat.pow_pos (by decide)) ppos
    calc
      3^i*(8*p)-1 = 8*(3^i*p)-1 := by congr 1 <;> ac_rfl
      _ = 7+8*(3^i*p-1) := by omega
  rw [endpoint, Nat.add_mul_mod_self_left]

/-- Three clocks move the positive representative of the `-10,-5,-7`
cycle down by three padding bits. -/
private theorem minus_ten_anchor_three_steps (k : Nat) :
    iterate (9*2^(k+6)-10) 3 = 81*2^(k+3)-10 := by
  have p4 : 0 < 2^(k+4) := Nat.pow_pos (by decide)
  have p3 : 0 < 2^(k+3) := Nat.pow_pos (by decide)
  have first : 9*2^(k+6)-10 = 2*(9*2^(k+5)-5) := by
    rw [show k+6=(k+5)+1 by omega, Nat.pow_succ]
    omega
  have second : 9*2^(k+5)-5 = 1+2*(9*2^(k+4)-3) := by
    rw [show k+5=(k+4)+1 by omega, Nat.pow_succ]
    omega
  have third : 27*2^(k+4)-7 = 1+2*(27*2^(k+3)-4) := by
    rw [show k+4=(k+3)+1 by omega, Nat.pow_succ]
    omega
  change step (step (step (9*2^(k+6)-10))) = _
  rw [first, step_two_mul, second, step_one_add_two_mul,
    show 3*(9*2^(k+4)-3)+2 = 27*2^(k+4)-7 by omega,
    third, step_one_add_two_mul]
  omega

/-- At its matching clock, the positive `-10` representative has one of
the residues `6,3,1` modulo eight, never `7`. -/
private theorem minus_ten_anchor_ne_seven (j : Nat) :
    iterate (9*2^(j+3)-10) j % 8 ≠ 7 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
      by_cases small : j < 3
      · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases cases with rfl | rfl | rfl <;> decide
      · let k := j-3
        have jk : j = 3+k := by dsimp [k]; omega
        have shifted : 81*2^(k+3)-10 =
            (9*2^(k+3)-10)+2^(k+3)*72 := by
          have pos : 0 < 2^(k+3) := Nat.pow_pos (by decide)
          have large : 8 ≤ 2^(k+3) := by
            rw [Nat.pow_add]
            simp only [Nat.reducePow]
            have pk : 0 < 2^k := Nat.pow_pos (by decide)
            omega
          have lower : 10 ≤ 9*2^(k+3) := by omega
          calc
            81*2^(k+3)-10 = (9*2^(k+3)+72*2^(k+3))-10 := by
              congr 1
              omega
            _ = (9*2^(k+3)-10)+72*2^(k+3) :=
              Nat.sub_add_comm lower
            _ = (9*2^(k+3)-10)+2^(k+3)*72 := by ac_rfl
        rw [jk, show 3+k+3=k+6 by omega, iterate_add_steps,
          minus_ten_anchor_three_steps, shifted, iterate_add_pow_mul_mod_eight]
        exact ih k (by omega)

/-- Every positive lift of the `-10` representative avoids residue seven
for all clocks inside the padding budget. -/
private theorem minus_ten_shadow_ne_seven (h q j : Nat) (positive : 0 < q)
    (bounded : j ≤ h) :
    iterate (9*2^(h+3)*q-10) j % 8 ≠ 7 := by
  let p := 2^(h-j)*q-1
  have productPos : 0 < 2^(h-j)*q :=
    Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have pBack : p+1 = 2^(h-j)*q := by
    dsimp [p]
    omega
  have powerSplit : 2^(h+3)*q = 2^(j+3)*(p+1) := by
    rw [pBack, show h+3=(j+3)+(h-j) by omega, Nat.pow_add]
    ac_rfl
  have baseLarge : 10 ≤ 9*2^(j+3) := by
    have large : 8 ≤ 2^(j+3) := by
      rw [Nat.pow_add]
      simp only [Nat.reducePow]
      have pj : 0 < 2^j := Nat.pow_pos (by decide)
      omega
    omega
  have input : 9*2^(h+3)*q-10 =
      (9*2^(j+3)-10)+2^(j+3)*(9*p) := by
    have expand : 9*(2^(j+3)*(p+1)) =
        9*2^(j+3)+9*2^(j+3)*p := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      ac_rfl
    rw [show 9*2^(h+3)*q = 9*(2^(h+3)*q) by ac_rfl,
      powerSplit, expand]
    calc
      9*2^(j+3)+9*2^(j+3)*p-10 =
          (9*2^(j+3)-10)+9*2^(j+3)*p := Nat.sub_add_comm baseLarge
      _ = (9*2^(j+3)-10)+2^(j+3)*(9*p) := by ac_rfl
  rw [input, iterate_add_pow_mul_mod_eight]
  exact minus_ten_anchor_ne_seven j

/-- Explicit quotient form of the bounded independent-clock obstruction. -/
theorem explicit_normalized_pair_no_bounded_merge (h q i j : Nat)
    (positive : 0 < q) (leftClock : i ≤ h) (rightClock : j ≤ h) :
    iterate (2^(h+3)*q-1) i ≠ iterate (9*2^(h+3)*q-10) j := by
  intro collision
  have residues := congrArg (fun n : Nat => n % 8) collision
  change iterate (2^(h+3)*q-1) i % 8 =
    iterate (9*2^(h+3)*q-10) j % 8 at residues
  rw [minus_one_shadow_mod_eight h q i positive leftClock] at residues
  exact minus_ten_shadow_ne_seven h q j positive rightClock residues.symm

/-- If `z` is `-1` modulo `2^(h+3)`, then the normalized pair
`(z,9*z-1)` cannot merge at any independently chosen clocks at most `h`. -/
theorem normalized_pair_no_bounded_merge (z h q i j : Nat)
    (positive : 0 < q) (form : z+1 = 2^(h+3)*q)
    (leftClock : i ≤ h) (rightClock : j ≤ h) :
    iterate z i ≠ iterate (9*z-1) j := by
  have zForm : z = 2^(h+3)*q-1 := by omega
  have highForm : 9*z-1 = 9*2^(h+3)*q-10 := by
    let a := 2^(h+3)*q
    have sourcePos : 0 < a :=
      Nat.mul_pos (Nat.pow_pos (by decide)) positive
    have za : z = a-1 := by simpa only [a] using zForm
    calc
      9*z-1 = 9*a-10 := by rw [za]; omega
      _ = 9*2^(h+3)*q-10 := by dsimp [a]; congr 1 <;> ac_rfl
  rw [highForm, zForm]
  exact explicit_normalized_pair_no_bounded_merge h q i j positive leftClock rightClock

/-- Divisibility formulation of `normalized_pair_no_bounded_merge`. -/
theorem normalized_pair_no_bounded_merge_of_dvd (z h i j : Nat)
    (positive : 0 < z) (shadow : 2^(h+3) ∣ z+1)
    (leftClock : i ≤ h) (rightClock : j ≤ h) :
    iterate z i ≠ iterate (9*z-1) j := by
  obtain ⟨q, factor⟩ := shadow
  have qPositive : 0 < q := by
    cases q with
    | zero =>
        have impossible : z+1 = 0 := by simpa only [Nat.mul_zero] using factor
        omega
    | succ q => omega
  apply normalized_pair_no_bounded_merge z h q i j qPositive
  · omega
  · exact leftClock
  · exact rightClock

end CollatzMersenneShadow
