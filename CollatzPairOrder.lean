import CollatzBalancedPairs
import CollatzHankelGrowth

/-!
# A horizon bound for recurrences of the raw pair bits

For the aligned (1,2)/(2,1) family, a signed combination D of states whose
digit combination vanishes obeys 8 D' = 9 D. Its initial value is divisible
by a power of eight. At the other end of the interval the states can be
recovered from the endpoint up to an error of less than one. Combining
the two constraints bounds the horizon of a short rational recurrence
on the *unweighted* pair digits, even if its coefficients are very large.
-/

namespace CollatzPairOrder

open CollatzBalancedPairs CollatzHankelBox CollatzHankelGrowth

variable {w e : Nat → Nat} {n : Nat}

private theorem transport (h : Path w e n) (p : List Int) (i : Nat)
    (room : i + p.length ≤ n) :
    8 * applyAt p w (i+1) = 9 * applyAt p w i + applyAt p e i := by
  induction p generalizing i with
  | nil => simp [applyAt, dot]
  | cons c p ih =>
    rw [List.length_cons] at room
    have step : 8 * (w (i+1) : Int) = 9 * (w i : Int) + (e i : Int) := by
      have := h.link i (by omega)
      omega
    rw [cons_at, cons_at, cons_at, Int.mul_add, Int.mul_left_comm 8 c, step,
      Int.mul_add c, Int.mul_left_comm c 9, ih (i+1) (by omega), Int.mul_add 9]
    omega

/-- A zero digit combination moves an exact integer multiple of 8^N at
the beginning to the same multiple of 9^N at the end. -/
theorem transfer (h : Path w e n) (p : List Int) (N : Nat)
    (room : N + p.length ≤ n+1) (ann : ∀ i < N, applyAt p e i = 0) :
    ∃ a : Int, applyAt p w 0 = (↑(8^N : Nat) : Int) * a ∧
      applyAt p w N = (↑(9^N : Nat) : Int) * a := by
  have eq (i : Nat) (hi : i ≤ N) :
      (↑(8^i : Nat) : Int) * applyAt p w i = (↑(9^i : Nat) : Int) * applyAt p w 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.pow_succ', Int.natCast_mul, Int.natCast_mul, Int.mul_assoc,
        show ((8 : Nat) : Int) = 8 by rfl, transport h p i (by omega), ann i hi,
        Int.add_zero, Int.mul_left_comm, ih (by omega), ← Int.mul_assoc]
      rfl
  have last := eq N (Nat.le_refl _)
  have dvd : (↑(8^N : Nat) : Int) ∣ (↑(9^N : Nat) : Int) * applyAt p w 0 :=
    ⟨_, last.symm⟩
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at dvd
  have cop : Nat.Coprime (8^N) (9^N) := Nat.Coprime.pow N N (by decide)
  obtain ⟨a, ha⟩ := Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_left dvd)
  refine ⟨a, ha, Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr
    (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 8) (n := N)))) ?_⟩
  rw [last, ha, Int.mul_left_comm]

/-- The integer 8^d P(9/8), allowing trailing zero coefficients. -/
def evalPair (d : Nat) : List Int → Int
  | [] => 0
  | c :: p => c * (↑(8^d : Nat) : Int) + 9 * evalPair (d-1) p

/-- Divide a polynomial vanishing at 9/8 by 8X−9, with integer coefficients
and without increasing its mass. The last field is the quotient identity
evaluated on a finite path. -/
private theorem divide (d : Nat) (p : List Int) (len : p.length ≤ d+1)
    (root : evalPair d p = 0) :
    ∃ q : List Int, q.length ≤ p.length - 1 ∧ mass q ≤ mass p ∧ (mass q = 0 → mass p = 0) ∧
      ∀ {w e : Nat → Nat} {n : Nat}, Path w e n → ∀ i, i+d ≤ n →
        applyAt p w i = applyAt q e i := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => exact ⟨[], by simp [mass, applyAt, dot]⟩
    | cons c p =>
      have hp : p = [] := by simpa using len
      subst p
      simp [evalPair] at root
      exact ⟨[], by simp [root, mass, applyAt, dot]⟩
  | succ d ih =>
    cases p with
    | nil => exact ⟨[], by simp [mass, applyAt, dot]⟩
    | cons c p =>
      rw [evalPair, Nat.succ_sub_one] at root
      have dvd : ((9 : Nat) : Int) ∣ c * (↑(8^(d+1) : Nat) : Int) :=
        ⟨-evalPair d p, by omega⟩
      rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at dvd
      have cop : Nat.Coprime 9 (8^(d+1)) := Nat.Coprime.pow_right _ (by decide)
      obtain ⟨a, ha⟩ := Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_right dvd)
      change c = 9 * a at ha
      cases p with
      | nil =>
        rw [evalPair, Int.mul_zero, Int.add_zero] at root
        have zero := (Int.mul_eq_zero.mp root).resolve_right
          (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
        exact ⟨[], by simp [zero, mass, applyAt, dot]⟩
      | cons b p =>
        have next : evalPair d ((b+8*a) :: p) = 0 := by
          rw [evalPair, ha, Nat.pow_succ', Int.natCast_mul,
            show ((8 : Nat) : Int) = 8 by rfl, ← Int.mul_assoc, Int.mul_assoc 9 a 8,
            Int.mul_comm a 8, Int.mul_assoc 9] at root
          rw [evalPair, Int.add_mul]
          omega
        obtain ⟨q, lq, mq, zq, idq⟩ := ih ((b+8*a) :: p) (by simpa using len) next
        refine ⟨(-a) :: q, by simp at lq ⊢; exact lq, ?_, ?_, ?_⟩
        · have upper := Int.natAbs_add_le b (8*a)
          simp only [mass, ha, Int.natAbs_mul, Int.natAbs_neg,
            show (8:Int).natAbs = 8 by rfl, show (9:Int).natAbs = 9 by rfl] at mq upper ⊢
          omega
        · intro zero
          rw [mass, Int.natAbs_neg] at zero
          have az := Int.natAbs_eq_zero.mp (show a.natAbs = 0 by omega)
          have rest := zq (by omega)
          simpa [mass, ha, az] using rest
        · intro w e n h i hi
          have step : 8 * (w (i+1) : Int) = 9 * (w i : Int) + (e i : Int) := by
            have := h.link i (by omega)
            omega
          rw [cons_at, cons_at, cons_at, ← idq h (i+1) (by omega), cons_at,
            ha, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.neg_mul]
          have eq := congrArg (a * ·) step
          dsimp only at eq
          rw [Int.mul_left_comm a 8, Int.mul_add, Int.mul_left_comm a 9] at eq
          omega


private theorem approx (h : Path w e n) (i d : Nat) (p : List Int)
    (room : i+d ≤ n) (len : p.length ≤ d+1) :
    ((↑(9^d : Nat) : Int) * applyAt p w i - evalPair d p * (w (i+d) : Int)).natAbs
      ≤ 9^d * mass p := by
  induction d generalizing i p with
  | zero =>
    cases p with
    | nil => simp [evalPair, applyAt, dot, mass]
    | cons c p =>
      have hp : p = [] := by simpa using len
      simp [hp, evalPair, applyAt, dot, mass]
  | succ d ih =>
    cases p with
    | nil => simp [evalPair, applyAt, dot, mass]
    | cons c p =>
      have gap : ((↑(9^(d+1) : Nat) : Int) * w i -
          (↑(8^(d+1) : Nat) : Int) * w (i+(d+1))).natAbs ≤ 9^(d+1) := by
        obtain ⟨lo,hi⟩ := h.growth i (d+1) room
        rw [Nat.mul_succ, Nat.mul_succ] at hi
        have aux (a b c t : Nat) (h1 : a ≤ b) (h2 : b+t ≤ a+c) :
            ((a:Int) - b).natAbs ≤ c := by omega
        rw [← Int.natCast_mul, ← Int.natCast_mul]
        exact aux _ _ _ _ lo hi
      have tail := ih (i+1) p (by omega) (by simpa using len)
      let R := (↑(9^d : Nat) : Int) * applyAt p w (i+1) -
          evalPair d p * (w (i+1+d) : Int)
      let L := (↑(9^(d+1) : Nat) : Int) * w i -
          (↑(8^(d+1) : Nat) : Int) * w (i+(d+1))
      have split : ((↑(9^(d+1) : Nat) : Int) * applyAt (c::p) w i -
          evalPair (d+1) (c::p) * (w (i+(d+1)) : Int)) = c*L + 9*R := by
        unfold L R
        rw [cons_at, evalPair, Nat.succ_sub_one, show i+1+d=i+(d+1) by omega,
          Int.mul_add, Int.mul_left_comm _ c, Int.add_mul, Int.mul_assoc,
          Int.mul_assoc 9, Int.mul_sub c, Int.mul_sub 9, Nat.pow_succ' (m:=9),
          Int.natCast_mul, show ((9 : Nat) : Int) = 9 by rfl,
          Int.mul_assoc 9, Int.mul_assoc 9]
        omega
      rw [split, mass, Nat.mul_add]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul, Int.natAbs_mul, show (9:Int).natAbs = 9 by rfl,
        Nat.mul_comm _ c.natAbs, Nat.pow_succ' (m:=9), Nat.mul_assoc]
      have gg : L.natAbs ≤ 9^(d+1) := gap
      rw [Nat.pow_succ' (m:=9)] at gg
      exact Nat.add_le_add (Nat.mul_le_mul_left _ gg) (Nat.mul_le_mul_left _ tail)

private theorem initial (h : Path w e n) (i d : Nat) (p : List Int)
    (room : i+d ≤ n) (len : p.length ≤ d+1) :
    (applyAt p w i).natAbs ≤ mass p * w (i+d) := by
  induction p generalizing i d with
  | nil => simp [applyAt, dot, mass]
  | cons c p ih =>
    have mono : w i ≤ w (i+d) := by
      clear len
      induction d with
      | zero => exact Nat.le_refl _
      | succ d prev =>
        have := h.link (i+d) room
        rw [← Nat.add_assoc]
        exact Nat.le_trans (prev (by omega)) (by omega)
    rw [cons_at, mass, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ mono)
    cases d with
    | zero =>
      have hp : p = [] := by simpa using len
      simp [hp, applyAt, dot, mass]
    | succ d =>
      rw [show i+(d+1)=i+1+d by omega]
      exact ih _ _ (by omega) (by simpa using len)

/-- A short signed relation among the bits either needs a large seed
or forces a small endpoint. No bound on the intervening states is assumed. -/
theorem relation_bound (N d : Nat) (h : Path w e (N+d)) (p : List Int)
    (len : p.length ≤ d+1) (pos : 0 < mass p)
    (ann : ∀ i < N, applyAt p e i = 0)
    (small : mass p * (9^d * (w 0+1)) < 8^(N+d)) :
    w (N+d) ≤ 9^d * mass p := by
  have low : (applyAt p w 0).natAbs < 8^N := by
    apply Nat.lt_of_mul_lt_mul_left (a := 8^d)
    have upper := (h.growth 0 d (by omega)).2
    have bound := initial h 0 d p (by omega) len
    rw [Nat.add_comm N d, Nat.pow_add] at small
    calc
      _ ≤ 8^d * (mass p * w (0+d)) := Nat.mul_le_mul_left _ bound
      _ = mass p * (8^d * w (0+d)) := Nat.mul_left_comm _ _ _
      _ ≤ mass p * (9^d * (w 0+1)) := Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) upper)
      _ < _ := small
  obtain ⟨a, start, finish⟩ := transfer h p N (by omega) ann
  rw [start, Int.natAbs_mul, Int.natAbs_natCast] at low
  have az : a = 0 := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_le_of_lt low (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne))
  rw [az, Int.mul_zero] at finish
  by_cases root : evalPair d p = 0
  · obtain ⟨q, lq, mq, zq, qeq⟩ := divide d p len root
    have qp : 0 < mass q := Nat.pos_of_ne_zero (fun z => Nat.ne_of_gt pos (zq z))
    have shorter : q.length < p.length := by
      have nz : p ≠ [] := by intro eq; subst p; exact Nat.lt_irrefl _ pos
      have := List.length_pos_iff.mpr nz
      omega
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ mq)
    apply relation_bound N d h q (by omega) qp _ (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ mq) small)
    intro i hi
    rw [← qeq h i (by omega)]
    obtain ⟨c, eq, last⟩ := transfer h p i (by omega) (fun j hj => ann j (by omega))
    rw [az, Int.mul_zero] at start
    rw [start] at eq
    have cz := (Int.mul_eq_zero.mp eq.symm).resolve_left
      (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
    rw [last, cz, Int.mul_zero]
  · have bound := approx h N d p (Nat.le_refl _) len
    rw [finish, Int.mul_zero, Int.zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast] at bound
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr root)) bound
termination_by p.length

/-- Only the number of rows, width and coefficient budget enter the
count. No height bound on the original recurrence is required. -/
theorem recurrence_bound (N d r H : Nat) (h : Path w e (N+d))
    (recurs : Recurs e r (N+d)) (count : ((d+1)*H+1)^r < (H+1)^(d+1)) :
    8^(N+d) ≤ (d+1)*H * (9^d * (w 0+1)) ∨ w (N+d) ≤ 9^d * ((d+1)*H) := by
  by_cases huge : 8^(N+d) ≤ (d+1)*H * (9^d * (w 0+1))
  · exact Or.inl huge
  right
  have more : ((d+1)*1*H+1)^(min r N) < (H+1)^(d+1) := by
    rw [Nat.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.min_le_left _ _)) count
  obtain ⟨p, len, pos, cap, init⟩ := box_of_count (min r N) (d+1) 1 H
    (fun i j => e (i+j)) (fun i hi j hj => h.bit _ (by omega)) more
  have ann := propagate_width e r N d p (Nat.le_of_eq len) recurs init
  have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (9^d * (w 0+1)) cap)
    (Nat.lt_of_not_ge huge)
  exact Nat.le_trans (relation_bound N d h p (Nat.le_of_eq len) pos ann small)
    (Nat.mul_le_mul_left _ cap)

private theorem count_budget (r d k : Nat) (lo : r ≤ d) (big : r ≤ k*(d+1-r)) :
    let m := d+1
    let H := m^k
    (m*H+1)^r < (H+1)^m := by
  intro m H
  have more : r < m := by unfold m; omega
  have cmp : m^r < (H+1)^(m-r) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < m) big)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
  calc
    _ ≤ (m*(H+1))^r := Nat.pow_le_pow_left (by rw [Nat.mul_succ]; omega) _
    _ = m^r * (H+1)^r := Nat.mul_pow _ _ _
    _ < (H+1)^(m-r) * (H+1)^r := Nat.mul_lt_mul_of_pos_right cmp (Nat.pow_pos (by omega))
    _ = _ := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]

/-- For any integer k > 0 take d = r + floor(r/k). The right side
then costs polynomial overhead and a factor 9^d beyond 8^n. For each
fixed k, taking logarithms on an infinite path gives a lower limit on
order divided by length of (k/(k+1)) log₉(9/8). -/
theorem power_bound (r d k : Nat) (h : Path w e n) (recurs : Recurs e r n)
    (lo : r ≤ d) (big : r ≤ k*(d+1-r)) :
    9^n ≤ 8^n * (9^d * ((d+1)^(k+1) * (w 0+1))) := by
  by_cases early : n < d
  · apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 8)))
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt early))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))
  obtain ⟨N, eq⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  rw [Nat.add_comm] at eq
  subst n
  rw [Nat.pow_succ' (m := d+1)]
  rcases recurrence_bound N d r ((d+1)^k) h recurs (count_budget r d k lo big) with huge | low
  · have cmp : 9^(N+d) ≤ 8^(N+d) * 8^(N+d) := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    rw [Nat.mul_left_comm] at huge
    exact Nat.le_trans cmp (Nat.mul_le_mul_left _ huge)
  · have grow := (h.growth 0 (N+d) (by omega)).1
    rw [Nat.zero_add] at grow
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < w 0 by have := h.start; omega))
    exact Nat.le_trans grow (Nat.mul_le_mul_left _ (Nat.le_trans low
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega : 0 < w 0 + 1)))))

private theorem rate (n d t : Nat) (h : 9^n ≤ 8^n * (9^d * 2^t)) :
    n ≤ 19*d + 6*t := by
  let s := 19*d+6*t
  have step : 8^s * (9^d * 2^t) ≤ 9^s := by
    unfold s
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
    calc
      _ = ((8^19)*9)^d * ((8^6)*2)^t := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d)
        (Nat.pow_le_pow_left (by decide) t)
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  have pos : 0 < k := by omega
  rw [hk, Nat.pow_add, Nat.pow_add (a := 8), Nat.mul_comm (8^s), Nat.mul_assoc,
    Nat.mul_comm (9^s)] at h
  have lt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide : 8 < 9) (Nat.ne_of_gt pos))
    (Nat.pow_pos (by decide : 0 < 9) (n := s))
  exact Nat.not_le_of_lt lt (Nat.le_trans h (Nat.mul_le_mul_left _ step))

/-- A uniform finite inequality. With a fixed seed, the two bit widths
cost only a constant and a logarithm of the order. Thus the raw pair
digits on an infinite path would have at least linear recurrence order. -/
theorem linear_bound (r a b : Nat) (h : Path w e n) (recurs : Recurs e r n)
    (seed : w 0 < 2^a) (width : 20*r/19 < 2^b) :
    n ≤ 20*r + 6*(20*b+a) := by
  let d := 20*r/19
  let C := (d+1)*(d+1)^19
  have cap : C * (w 0+1) ≤ 2^(20*b+a) := by
    rw [Nat.pow_add, Nat.mul_comm 20 b, Nat.pow_mul]
    apply Nat.mul_le_mul _ seed
    unfold C
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_left width _
  have bound := power_bound r d 19 h recurs (by unfold d; omega) (by unfold d; omega)
  rw [Nat.pow_succ' (m := d+1)] at bound
  have result := rate n d (20*b+a) (Nat.le_trans bound
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)))
  unfold d at *
  omega

end CollatzPairOrder
