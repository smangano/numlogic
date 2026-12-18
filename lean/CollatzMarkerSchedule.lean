import CollatzInterleavedRepeats

/-! Repetition bound for Thue–Morse interleaved with a periodic marker. -/
namespace CollatzMarkerSchedule
open CollatzInterleaved

def marker (n : Nat) : Nat := if n % 257 = 0 then 1 else 0

def digit (n : Nat) : Nat := if n % 2 = 0 then tm (n/2) else marker (n/2)

theorem read_tm (n : Nat) : digit (2*n) = tm n := by simp [digit]
theorem read_marker (n : Nat) : digit (2*n+1) = marker n := by
  simp [digit, show (2*n+1)/2=n by omega]

private theorem split_odd (n : Nat) (hn : 0 < n) :
    ∃ a b : Nat, b % 2 = 1 ∧ n = 2^a*b := by
  by_cases odd : n % 2 = 1
  · exact ⟨0, n, odd, by simp⟩
  · obtain ⟨a, b, hb, eq⟩ := split_odd (n/2) (by omega)
    refine ⟨a+1, b, hb, ?_⟩
    rw [Nat.pow_succ', Nat.mul_assoc, ← eq]
    omega
termination_by n

/-- A long match cannot exchange the two lanes. In the marker lane there is a
run of six zeros soon after every cut, whereas Thue–Morse has no such run. -/
private theorem odd_shift_short (i d k : Nat) (hd : d%2=1)
    (same : ∀ h < k, digit (i+h) = digit (i+d+h)) : k ≤ 540 := by
  apply Classical.byContradiction
  intro short
  let offset := i%2
  let u := (i+offset)/2
  let v := (i+d+offset)/2
  let skip := 257*(v/257+1)+1-v
  have even_lane : i+offset=2*u := by dsimp [u, offset]; omega
  have odd_lane : i+d+offset=2*v+1 := by dsimp [v, offset]; omega
  have range : skip ≤ 258 := by dsimp [skip]; omega
  have pos : v+skip=257*(v/257+1)+1 := by dsimp [skip]; omega
  have values (t : Nat) (ht : t < 6) : tm (u+skip+t)=0 := by
    have eq := same (offset+2*(skip+t)) (by dsimp [offset]; omega)
    rw [show i+(offset+2*(skip+t))=2*(u+skip+t) by omega,
      show i+d+(offset+2*(skip+t))=2*(v+skip+t)+1 by omega,
      read_tm, read_marker] at eq
    have nonzero : (v+skip+t)%257 ≠ 0 := by rw [pos]; omega
    simpa [marker, nonzero] using eq
  have bound := tm_repeat_bound (i:=u+skip) (a:=0) (b:=1) (k:=5) (by decide)
    (by
      intro h hh
      rw [values h (by omega), show u+skip+2^0*1+h = u+skip+(h+1) by omega,
        values (h+1) (by omega)])
  omega

/-- Any two equal blocks, at any pair of distinct starting positions, either
have bounded length or meet a slope strictly below the Collatz repeat bound. -/
theorem repeat_bound {i j k : Nat} (lt : i < j)
    (same : ∀ h < k, digit (i+h)=digit (j+h)) :
    k ≤ 540 ∨ 257*(k-1) ≤ 4*(j-i) := by
  by_cases short : k ≤ 540
  · exact Or.inl short
  let d := j-i
  have idx : j = i+d := by dsimp [d]; omega
  by_cases odd : d%2=1
  · exact Or.inl (odd_shift_short i d k odd (by simpa [← idx] using same))
  right
  let s := d/2
  have gap : j = i+2*s := by dsimp [s]; omega
  let off := 1-i%2
  let v := (i+off)/2
  let wait := 257*(v/257+1)-v
  have first : i+off=2*v+1 := by dsimp [off,v]; omega
  have next : v+wait=257*(v/257+1) := by dsimp [wait]; omega
  have size : wait ≤ 257 := by dsimp [wait]; omega
  have markEq := same (off+2*wait) (by dsimp [off]; omega)
  rw [show i+(off+2*wait)=2*(v+wait)+1 by omega,
    show j+(off+2*wait)=2*(v+wait+s)+1 by omega, read_marker, read_marker] at markEq
  have div : s % 257 = 0 := by
    apply Classical.byContradiction
    intro fail
    have a : (v+wait)%257=0 := by rw [next]; omega
    have b : (v+wait+s)%257 ≠ 0 := by rw [next]; omega
    simp [marker, a, b] at markEq
  obtain ⟨a,b,hb,form⟩ := split_odd (s/257) (by omega)
  have sform : s=2^a*(257*b) := by
    calc s = 257*(s/257) := by omega
         _ = _ := by rw [form]; ac_rfl
  let o := i%2
  let u := (i+o)/2
  have bit : i+o=2*u := by dsimp [o,u]; omega
  have eqTM (h : Nat) (hh : h < k/2) : tm (u+h)=tm (u+2^a*(257*b)+h) := by
    have e := same (o+2*h) (by dsimp [o]; omega)
    rw [show i+(o+2*h)=2*(u+h) by omega,
      show j+(o+2*h)=2*(u+2^a*(257*b)+h) by omega, read_tm, read_tm] at e
    exact e
  have bound := tm_repeat_bound (i:=u) (a:=a) (b:=257*b) (k:=k/2) (by omega) eqTM
  have smaller := Nat.mul_le_mul_left (2^a) (show 257 ≤ 257*b by omega)
  rw [← sform, Nat.mul_comm (2^a) 257] at smaller
  omega

private theorem loosen (B j : Nat) : B*9^j < (B+1)*9^j :=
  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (Nat.pow_pos (by decide))

set_option exponentiation.threshold 600 in
/-- A single threshold passes the seed inequality at every repeated block. -/
theorem all_repeats_pass {i j k : Nat} (lt : i < j)
    (same : ∀ h < k, digit (i+h)=digit (j+h)) :
    (8:Nat)^(j+k) < (8^540+1)*9^j := by
  suffices bound : 8^(j+k) ≤ 8^540*9^j from
    Nat.lt_of_le_of_lt bound (loosen (8^540) j)
  by_cases small : k ≤ 540
  · rw [Nat.add_comm j k, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small) (Nat.pow_le_pow_left (by decide) j)
  have slope := (repeat_bound lt same).resolve_left small
  let t := k-1
  let r := j-64*t
  have jSplit : j=64*t+r := by dsimp [t,r]; omega
  have eSplit : j+k=1+(65*t+r) := by dsimp [t,r]; omega
  have core : 8^(65*t) ≤ 9^(64*t) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) t
  have scale : 8^1 ≤ (8:Nat)^540 := Nat.pow_le_pow_right (by decide) (by decide)
  calc 8^(j+k) = 8^1 * (8^(65*t)*8^r) := by rw [eSplit, Nat.pow_add, Nat.pow_add]
       _ ≤ 8^540 * (9^(64*t)*9^r) :=
         Nat.mul_le_mul scale (Nat.mul_le_mul core (Nat.pow_le_pow_left (by decide) r))
       _ = 8^540 * 9^j := by rw [← Nat.pow_add, ← jSplit]

end CollatzMarkerSchedule
