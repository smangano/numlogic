import CollatzSeedBound
import CollatzGapWeight

/-!
# Removing the gap-language restriction

A visit below 2^w whose next k odd steps consume at least w clocks
goes to a visit below 6·3^k. When that is at most half the original
cutoff, recurse on those endpoints. All other visits are counted by
a weighted binary parity estimate or belong to the last k positions.
The argument is uniform for both machines and arbitrary positive gaps.
-/

namespace CollatzGapOccupancy

open CollatzTernaryHistory CollatzGapLanguage CollatzGapWeight CollatzSeedBound

variable {g : Bool} {y a : Nat → Nat} {n : Nat}

private theorem envelope (tr : Trace g y a n) (i k : Nat) (hi : i+k ≤ n) :
    2^(clocks a (i+k)) * (y (i+k)+5) ≤
      3^k * (2^(clocks a i)*y i + 5 * 2^(clocks a (i+k))) := by
  induction k with
  | zero => simp [Nat.mul_add, Nat.mul_comm]
  | succ k ih =>
    let j := i+k
    have hj : j < n := hi
    have le : 2^(clocks a j) ≤ 2^(clocks a (j+1)) :=
      Nat.pow_le_pow_right (by decide) (by rw [clocks]; omega)
    have step : 2^(clocks a (j+1)) * y (j+1) ≤
        3 * (2^(clocks a j) * y j) + 5 * 2^(clocks a j) := by
      rw [clocks, Nat.pow_add, Nat.mul_assoc, tr.link j hj, Nat.mul_add, Nat.mul_left_comm _ 3]
      have off : offset g (a j) ≤ 5 := by unfold offset; split <;> omega
      have cost := Nat.mul_le_mul_left (2^(clocks a j)) off
      rw [Nat.mul_comm _ 5] at cost
      omega
    have prev := ih (by omega)
    change 2^(clocks a (j+1)) * (y (j+1)+5) ≤
      3^(k+1) * (2^(clocks a i)*y i + 5 * 2^(clocks a (j+1)))
    have move : 3^k * (2^(clocks a i)*y i + 5 * 2^(clocks a j)) +
        5*(2^(clocks a (j+1))-2^(clocks a j)) ≤
        3^k * (2^(clocks a i)*y i + 5 * 2^(clocks a (j+1))) := by
      have paid := Nat.mul_le_mul_right (5*(2^(clocks a (j+1))-2^(clocks a j)))
        (show 1 ≤ 3^k from Nat.pow_pos (by decide))
      rw [Nat.one_mul] at paid
      apply Nat.le_trans (Nat.add_le_add_left paid _)
      rw [← Nat.mul_add, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le le]
      exact Nat.le_refl _
    change 2^(clocks a j) * (y j+5) ≤ _ at prev
    rw [Nat.mul_add, Nat.mul_comm _ 5] at prev
    rw [Nat.mul_add, Nat.mul_comm _ 5, Nat.pow_succ', Nat.mul_assoc 3]
    change _ ≤ 3^k * (2^(clocks a i)*y i + 5 * 2^(clocks a j)) at prev
    omega

private theorem shrink (tr : Trace g y a n) (i k w : Nat) (hi : i+k ≤ n)
    (start : y i < 2^w) (late : clocks a i + w ≤ clocks a (i+k)) :
    y (i+k) < 6 * 3^k := by
  have head := Nat.mul_le_mul_left (2^(clocks a i)) (Nat.le_of_lt start)
  rw [← Nat.pow_add] at head
  have le := Nat.le_trans head (Nat.pow_le_pow_right (by decide : 0 < 2) late)
  have est := Nat.le_trans (envelope tr i k hi) (Nat.mul_le_mul_left (3^k)
    (Nat.add_le_add_right le (5 * 2^(clocks a (i+k)))))
  have simple : 2^(clocks a (i+k)) + 5 * 2^(clocks a (i+k)) = 6 * 2^(clocks a (i+k)) := by omega
  rw [simple, Nat.mul_comm 6, Nat.mul_left_comm, Nat.mul_comm _ 6] at est
  have := Nat.le_of_mul_le_mul_left est (Nat.two_pow_pos _)
  omega

private theorem split_length (ts : List Nat) (p : Nat → Bool) :
    ts.length = (ts.filter p).length + (ts.filter (fun i => !(p i))).length := by
  simpa using (List.filter_append_perm p ts).length_eq.symm

private theorem remaining (ts : List Nat) (nd : ts.Nodup) (k : Nat)
    (late : ∀ i ∈ ts, i ≤ n ∧ n < i+k) : ts.length ≤ k := by
  let rev := fun i => n-i
  have distinct : (ts.map rev).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    have := late i hi
    have := late j hj
    unfold rev at eq
    omega
  have sub : ts.map rev ⊆ List.range k := by
    intro z hz
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
    apply List.mem_range.mpr
    have := late i mem
    unfold rev
    omega
  simpa using size_of_subset _ _ distinct sub

private theorem margin (w k : Nat) (le : k ≤ w) : k * (3^k * 2^(w-k)) ≤ 5^w := by
  have h : k*3^k ≤ 5^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      match k with
      | 0 => decide
      | 1 => decide
      | k+2 =>
        have h := ih (by omega)
        rw [Nat.pow_succ 3 (k+2), Nat.pow_succ 5 (k+2), Nat.succ_mul,
          ← Nat.mul_assoc (k+2)]
        have : 2*3^(k+2) ≤ (k+2)*3^(k+2) := Nat.mul_le_mul_right _ (by omega)
        omega
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _))
    (by rw [← Nat.pow_add, Nat.add_sub_of_le le]; exact Nat.le_refl _)

/-- Direct estimate before rounding to convenient powers.
The 5 on the right pays for the last k indices and the recursion. -/
theorem visits (tr : Trace g y a n) (diff : Distinct y n)
    (w k : Nat) (le : k ≤ w) (room : 12*3^k ≤ 2^w)
    (ts : List Nat) (nd : ts.Nodup) (small : ∀ i ∈ ts, i ≤ n ∧ y i < 2^w) :
    ts.length * (3^k * 2^(w-k)) ≤ 5 * 5^w := by
  induction k generalizing w ts with
  | zero =>
    have ys : (ts.map y).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nd
      intro i j hi hj ne eq
      exact ne (diff i (small i hi).1 j (small j hj).1 eq)
    have sub : ts.map y ⊆ List.range (2^w) := by
      intro z hz
      obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
      exact List.mem_range.mpr (small i mem).2
    have cap : ts.length ≤ 2^w := by simpa using size_of_subset _ _ ys sub
    have h := Nat.mul_le_mul_right (2^w) cap
    rw [← Nat.mul_pow] at h
    have := Nat.le_trans h (Nat.pow_le_pow_left (by decide : 2*2 ≤ 5) _)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    omega
  | succ k ih =>
    cases w with
    | zero => omega
    | succ w =>
      let inside := fun i => decide (i+(k+1) ≤ n)
      let quick := fun i => decide (clocks a (i+(k+1)) < clocks a i + (w+1))
      let valid := ts.filter inside
      let fast := valid.filter quick
      let slow := valid.filter (fun i => !(quick i))
      let rest := ts.filter (fun i => !(inside i))
      let D := 3^(k+1) * 2^((w+1)-(k+1))
      have good (i : Nat) (hi : i ∈ valid) : i ∈ ts ∧ i+(k+1) ≤ n := by
        simpa [valid, inside] using hi
      have validND : valid.Nodup := nd.sublist List.filter_sublist
      have short := fast_bound tr diff (w+1) (k+1) fast (validND.sublist List.filter_sublist)
        (by
          intro i hi
          obtain ⟨mem, q⟩ := List.mem_filter.mp hi
          exact ⟨(good i mem).2, (small i (good i mem).1).2, of_decide_eq_true q⟩)
      have first : fast.length * D ≤ 5^(w+1) := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (k+1))
        dsimp [D]
        rw [Nat.mul_assoc fast.length, Nat.mul_assoc (3^(k+1)), Nat.pow_sub_mul_pow _ le,
          ← Nat.mul_assoc]
        exact short
      have last : rest.length * D ≤ 5^(w+1) := by
        apply Nat.le_trans _ (margin _ _ le)
        apply Nat.mul_le_mul_right
        apply remaining (n := n) rest (nd.sublist List.filter_sublist)
        intro i hi
        have mem : i ∈ ts ∧ n < i+(k+1) := by simpa [rest, inside] using hi
        exact ⟨(small i mem.1).1, mem.2⟩
      have fit : 6*3^(k+1) ≤ 2^w := by rw [Nat.pow_succ 2 w] at room; omega
      have next : 12*3^k ≤ 2^w := by rw [Nat.pow_succ 3 k] at fit; omega
      let shifted := slow.map (fun i => i+(k+1))
      have shiftedND : shifted.Nodup := by
        have aux : slow.Nodup := validND.sublist List.filter_sublist
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact List.Pairwise.imp (fun ne eq => ne (Nat.add_right_cancel eq)) aux
      have recursiveBound := ih w (by omega) next shifted shiftedND (by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        have mem : i ∈ valid ∧ clocks a i + (w+1) ≤ clocks a (i+(k+1)) := by
          simpa [slow, quick] using hi
        obtain ⟨orig, total⟩ := good i mem.1
        exact ⟨total, Nat.lt_of_lt_of_le (shrink tr _ _ _ total (small i orig).2 mem.2) fit⟩)
      rw [show shifted.length = slow.length by simp [shifted]] at recursiveBound
      have middle : slow.length * D ≤ 3*5^(w+1) := by
        rw [show D = 3*(3^k*2^(w-k)) by simp [D, Nat.pow_succ', Nat.mul_assoc],
          Nat.mul_left_comm slow.length, Nat.pow_succ' (n := w)]
        exact Nat.mul_le_mul_left _ recursiveBound
      have count : ts.length = (fast.length + slow.length) + rest.length := by
        have r : ts.length = valid.length + rest.length := split_length ts inside
        have t : valid.length = fast.length + slow.length := split_length valid quick
        omega
      change ts.length * D ≤ _
      rw [count, Nat.add_mul, Nat.add_mul]
      omega

set_option exponentiation.threshold 1024

/-- The constants express the preceding recursion on a geometric
grid. Their size only affects the cutoff in the eventual seed bound. -/
theorem arbitrary_gaps (tr : Trace g y a n) (diff : Distinct y n) :
    Sparse (2^491) (2^512) y n := by
  intro m ts nd small
  cases m with
  | zero =>
    have empty : ts = [] := by
      cases ts with
      | nil => rfl
      | cons i is =>
        obtain ⟨hi,lt⟩ := small i List.mem_cons_self
        have := tr.odd i hi
        rw [Nat.pow_zero] at lt
        omega
    simp [empty]
  | succ m =>
    let w := 512*m+512
    let k := 323*m+320
    have width : 2^w = (2^512)^(m+1) := by
      dsimp only [w]
      rw [Nat.pow_add, Nat.pow_mul, Nat.pow_succ (2^512) m]
    have space : 12*3^k ≤ 2^w := by
      dsimp only [w,k]
      rw [Nat.pow_add, Nat.pow_mul, Nat.pow_add, Nat.pow_mul, Nat.mul_left_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    have estimate := visits tr diff w k (by dsimp only [w,k]; omega) space ts nd
      (fun i hi => by rw [width]; exact small i hi)
    apply Nat.le_of_mul_le_mul_right (c := 3^k*2^(w-k)) _
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))
    apply Nat.le_trans estimate
    have base : 5*5^512 ≤ 2*2^491*(3^320*2^192) := by decide
    have rate : 5^512 ≤ 2^491*(3^323*2^189) := by decide
    have prod := Nat.mul_le_mul base (Nat.pow_le_pow_left rate m)
    rw [show w-k = 189*m+192 by dsimp only [w,k]; omega]
    dsimp only [w,k]
    rw [Nat.pow_add 5, Nat.pow_mul 5, Nat.pow_succ (2^491), Nat.pow_add 3,
      Nat.pow_mul 3, Nat.pow_add 2, Nat.pow_mul 2]
    rw [Nat.mul_pow, Nat.mul_pow] at prod
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using prod

theorem general_budget : Budget (2^491) (2^512) (3*2^491) 24 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- No restriction on the gap alphabet or on how the two machines
compare. The multiplier hypothesis and distinctness are still required. -/
theorem unrestricted_alphabet (p q K X : Nat) (rate : 491*p < 512*q) :
    ∃ r₀ : Nat, ∀ {g y a n}, Trace g y a n → Distinct y n → Stays y n →
      ∀ ts : List Nat, ts.Nodup → r₀ ≤ ts.length →
      (∀ i ∈ ts, i ≤ n ∧ (3^i)^q ≤ (K * ts.length^p) * (2^(clocks a i))^q) →
      X < y 0 := by
  have gap : (2^491)^p < (2^512)^q := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) rate
  obtain ⟨r, threshold⟩ := unbounded general_budget p q K X gap
  exact ⟨r, fun tr diff st => threshold tr diff st (arbitrary_gaps tr diff)⟩

end CollatzGapOccupancy
