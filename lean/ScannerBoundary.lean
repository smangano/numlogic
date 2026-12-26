import ScannerDuality

/-!
# Permanent scanner boundaries and the information in a discarded bit

Claude's boundary observation (MESSAGE_BOARD, 26 December 2026 13:13 UTC)
and the parity recovery obstruction to a loop of extensions. For a scanner
whose two emissions at each state differ, this recovery is the finite-input
case of the coding in Kingsbery et al., Theorem 4.8 (arXiv:0903.4226).
-/

namespace ScannerDuality.Scanner
open SmallMachineSlow (low)
variable {n : Nat} (M : Scanner n)

/-- State just before the bit of index j is read, starting at bit zero. -/
def after : Fin n → Nat → Nat → Fin n
  | q, _, 0 => q
  | q, x, j+1 => after (M.next q (low x)) (x/2) j

theorem scan_drop (q : Fin n) (x j : Nat) :
    M.scan q x / 2^j = M.scan (M.after q x j) (x / 2^j) := by
  induction j generalizing q x with
  | zero => simp [after]
  | succ j ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← M.scan_high, ih, after]

def Reset (x j : Nat) := M.after M.start x j = M.start

def Permanent (x j : Nat) := ∀ t, M.Reset (steps M.tick x t) j

theorem project_step {x j : Nat} (h : M.Reset x j) :
    M.tick x / 2^j = M.tick (x / 2^j) := by
  unfold Reset at h
  unfold tick
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, M.scan_drop, h]

theorem project {x j : Nat} (h : M.Permanent x j) (t : Nat) :
    steps M.tick x t / 2^j = steps M.tick (x / 2^j) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, M.project_step (h t), ih, steps]

/-- A return upstairs gives the same return time downstairs, which need
not be the least return time. -/
theorem project_return {x j p : Nat} (h : M.Permanent x j)
    (hp : steps M.tick x p = x) : steps M.tick (x / 2^j) p = x / 2^j := by
  rw [← M.project h, hp]

theorem project_escape {x j : Nat} (h : M.Permanent x j) :
    Escapes M.tick x ↔ Escapes M.tick (x / 2^j) := by
  constructor
  · intro esc b
    obtain ⟨t,ht⟩ := esc ((b+1)*2^j)
    refine ⟨t,fun s hs => ?_⟩
    rw [← M.project h]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
      (Nat.le_of_lt (ht s hs))
  · intro esc b
    obtain ⟨t,ht⟩ := esc b
    refine ⟨t,fun s hs => ?_⟩
    have he := ht s hs
    rw [← M.project h] at he
    exact Nat.lt_of_lt_of_le he (Nat.div_le_self _ _)

/-- A least positive escaping seed must break each nontrivial cut. -/
theorem least_escape_breaks {x : Nat} (esc : Escapes M.tick x)
    (least : ∀ y, 0 < y → Escapes M.tick y → x ≤ y)
    (j : Nat) (pos : 0 < j) (size : 2^j ≤ x) :
    ∃ t, ¬ M.Reset (steps M.tick x t) j := by
  apply Classical.byContradiction
  intro none
  have h : M.Permanent x j := fun t => Classical.byContradiction (fun e => none ⟨t,e⟩)
  have gt := Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)
  have lt := Nat.div_lt_self (by omega : 0 < x) gt
  exact Nat.not_lt.mpr (least _ (Nat.div_pos size (by omega)) ((M.project_escape h).mp esc)) lt

/-- The driver of the low block is the first emission of the high block. -/
def driver (x t : Nat) : Fin 2 := low (M.scan M.start (steps M.tick x t))

def Separates := ∀ q a b, M.out q a = M.out q b → a = b

private def Same : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k+1, x, y => low x = low y ∧ Same k (x/2) (y/2)

private theorem scan_recovers (perm : M.Separates) (q : Fin n) (k x y : Nat)
    (h : Same k (M.scan q x) (M.scan q y)) : Same k x y := by
  induction k generalizing q x y with
  | zero => trivial
  | succ k ih =>
    rw [Same, M.scan_low, M.scan_low, ← M.scan_high, ← M.scan_high] at h
    have e := perm _ _ _ h.1
    rw [e] at h
    exact ⟨e,ih _ _ _ h.2⟩

private theorem same_driver (perm : M.Separates) (k x y : Nat)
    (h : ∀ t < k, M.driver x t = M.driver y t) : Same k x y := by
  induction k generalizing x y with
  | zero => trivial
  | succ k ih =>
    apply M.scan_recovers perm M.start
    refine ⟨h 0 (by omega),ih (M.tick x) (M.tick y) ?_⟩
    intro t lt
    simpa only [driver, steps_first] using h (t+1) (by omega)

private theorem same_eq (k x y : Nat) (h : Same k x y) (sx : x < 2^k) (sy : y < 2^k) :
    x = y := by
  induction k generalizing x y with
  | zero => simp at sx sy; omega
  | succ k ih =>
    rw [Nat.pow_succ] at sx sy
    rw [Same] at h
    have d := ih _ _ h.2 (by omega) (by omega)
    have e : x % 2 = y % 2 := congrArg Fin.val h.1
    omega

theorem driver_injective (perm : M.Separates) {x y : Nat}
    (h : ∀ t, M.driver x t = M.driver y t) : x = y :=
  same_eq (max x y) x y (M.same_driver perm _ _ _ (fun t _ => h t))
    (Nat.lt_of_le_of_lt (Nat.le_max_left ..) Nat.lt_two_pow_self)
    (Nat.lt_of_le_of_lt (Nat.le_max_right ..) Nat.lt_two_pow_self)

/-- Record p consecutive discarded bits as a number below 2^p. -/
def record (x : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => 2*record x p + (M.driver x p).val

theorem record_lt (x p : Nat) : M.record x p < 2^p := by
  induction p with
  | zero => simp [record]
  | succ p ih =>
    have := (M.driver x p).isLt
    rw [record, Nat.pow_succ]
    omega

theorem record_eq {x y p : Nat} (h : M.record x p = M.record y p) :
    ∀ t < p, M.driver x t = M.driver y t := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [record, record] at h
    have := (M.driver x p).isLt
    have := (M.driver y p).isLt
    intro t ht
    by_cases e : t = p
    · subst t
      exact Fin.ext (by omega)
    · exact ih (by omega) t (by omega)

theorem cycle_steps {f : Nat → Nat} {x p : Nat} (ret : steps f x p = x) (t : Nat) :
    steps f x t = steps f x (t%p) := by
  calc
    _ = steps f x (t%p + t/p*p) := by rw [Nat.mul_comm (t/p), Nat.mod_add_div]
    _ = _ := by rw [Nat.add_comm, steps_add, steps_mul ret]

/-- In particular, at most 2^p integers return after p ticks. -/
theorem record_injection (perm : M.Separates) (p : Nat) (hp : 0 < p) :
    ∃ code : Nat → Fin (2^p), ∀ x y, steps M.tick x p = x →
      steps M.tick y p = y → code x = code y → x = y := by
  refine ⟨fun x => ⟨M.record x p, M.record_lt x p⟩, ?_⟩
  intro x y rx ry eq
  apply M.driver_injective perm
  intro t
  rw [driver, driver, cycle_steps rx t, cycle_steps ry t]
  exact M.record_eq (congrArg Fin.val eq) (t%p) (Nat.mod_lt _ hp)

/-- One edge between cycles represented by positive periodic seeds.
The driver of the part above a permanent cut on y matches a rotation
of the driver of x. The phase of y can be chosen arbitrarily. -/
def Lift (x y : Nat) : Prop :=
  Periodic M.tick x ∧ 0 < x ∧ Periodic M.tick y ∧ 0 < y ∧
    ∃ j a, 0 < j ∧ M.Permanent y j ∧
      ∀ t, M.driver (steps M.tick x a) t = M.driver (y / 2^j) t

/-- A nonempty path. Each edge may have a different cut and phase. -/
inductive Tower : Nat → Nat → Prop
  | single {x y} : M.Lift x y → Tower x y
  | more {x y z} : Tower x y → M.Lift y z → Tower x z

theorem lift_grows (perm : M.Separates) {x y : Nat} (edge : M.Lift x y)
    (t : Nat) (pos : 0 < steps M.tick x t) :
    ∃ s, steps M.tick x t < steps M.tick y s := by
  obtain ⟨⟨p,hp,ret⟩,_,_,_,j,a,hj,cut,eq⟩ := edge
  let s := a*p-a+t
  have h : steps M.tick y s / 2^j = steps M.tick x t := by
    rw [M.project cut, ← M.driver_injective perm eq, ← steps_add]
    have ha : a ≤ a*p := Nat.le_mul_of_pos_right a hp
    rw [show a+s = a*p+t by unfold s; omega,steps_add,steps_mul ret]
  have gt := Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)
  have big := Nat.div_le_self (steps M.tick y s) (2^j)
  exact ⟨s,by rw [← h]; exact Nat.div_lt_self (by omega) gt⟩

theorem tower_grows (perm : M.Separates) {x y : Nat} (path : M.Tower x y)
    (t : Nat) (pos : 0 < steps M.tick x t) :
    ∃ s, steps M.tick x t < steps M.tick y s := by
  induction path with
  | single e => exact M.lift_grows perm e t pos
  | more _ e ih =>
    obtain ⟨s,lt⟩ := ih
    obtain ⟨v,hv⟩ := M.lift_grows perm e s (Nat.lt_trans pos lt)
    exact ⟨v,Nat.lt_trans lt hv⟩

theorem tower_source {x y : Nat} (path : M.Tower x y) : Periodic M.tick x ∧ 0 < x := by
  induction path with
  | single e => exact ⟨e.1,e.2.1⟩
  | more _ _ ih => exact ih

/-- The last cycle cannot reproduce the first driver, even after
rotating the first by any number of ticks. -/
theorem no_driver_return (perm : M.Separates) {x y : Nat} (path : M.Tower x y)
    (a : Nat) : ¬ (∀ t, M.driver (steps M.tick x a) t = M.driver y t) := by
  intro h
  have rot := M.driver_injective perm h
  obtain ⟨⟨p,hp,ret⟩,pos⟩ := M.tower_source path
  have rep : Repeats M.tick x := ⟨0,p,hp,ret.symm⟩
  obtain ⟨b,hb⟩ := bound_of_repeat rep (fun z => z)
  have inc (k : Nat) : ∃ t, k < steps M.tick x t := by
    induction k with
    | zero => exact ⟨0,pos⟩
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨s,hs⟩ := M.tower_grows perm path t (by omega)
      rw [← rot, ← steps_add] at hs
      exact ⟨a+s,by omega⟩
  obtain ⟨t,ht⟩ := inc b
  exact Nat.not_lt.mpr (hb t) ht

theorem no_loop (perm : M.Separates) (x : Nat) : ¬ M.Tower x x :=
  fun path => M.no_driver_return perm path 0 (fun _ => rfl)

/-- The j low outputs and the state at their right edge are fixed
before reading any of the high input. -/
theorem low_block (q : Fin n) (x j : Nat) :
    M.after q (x % 2^j) j = M.after q x j ∧
    M.scan q (x % 2^j) % 2^j = M.scan q x % 2^j := by
  induction j generalizing q x with
  | zero => simp [after, Nat.mod_one]
  | succ j ih =>
    have lo : low (x % 2^(j+1)) = low x := by
      apply Fin.ext
      change x % 2^(j+1) % 2 = x % 2
      rw [Nat.pow_succ',Nat.mod_mul_right_mod]
    have hi : x % 2^(j+1) / 2 = x/2 % 2^j := by
      rw [Nat.pow_succ',Nat.mod_mul_right_div_self]
    obtain ⟨s,r⟩ := ih (M.next q (low x)) (x/2)
    constructor
    · rw [after, after, lo, hi, s]
    · have e : low (M.scan q (x % 2^(j+1))) = low (M.scan q x) := by
        rw [M.scan_low,M.scan_low,lo]
      have d := congrArg Fin.val e
      change M.scan q (x % 2^(j+1)) % 2 = M.scan q x % 2 at d
      rw [Nat.pow_succ', Nat.mod_mul (x := M.scan q _), Nat.mod_mul (x := M.scan q x)]
      rw [← Nat.pow_succ',d,← M.scan_high,← M.scan_high,lo,hi,r]

def blockStep (j v : Nat) (b : Fin 2) : Nat :=
  (M.scan M.start v % 2^j + 2^j * b.val) / 2

/-- The exact one-bit interface used in the finite search. -/
theorem driven {x j : Nat} (h : M.Reset x j) :
    M.tick x % 2^j = M.blockStep j (x % 2^j) (M.driver (x / 2^j) 0) := by
  unfold Reset at h
  unfold tick blockStep
  rw [(M.low_block M.start x j).2, ← Nat.mod_mul_left_div_self, Nat.mod_mul,
      M.scan_drop, h]
  rfl

theorem period_dvd {f : Nat → Nat} {x p q : Nat} (least : Least f x p)
    (ret : steps f x q = x) : p ∣ q := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases e : q%p = 0
  · exact e
  · have h := least.2.2 (q%p) (Nat.pos_of_ne_zero e) ((cycle_steps least.2.1 q).symm.trans ret)
    exact False.elim (Nat.not_lt.mpr h (Nat.mod_lt q least.1))

/-- The smaller least period divides the larger one. -/
theorem lift_period (perm : M.Separates) {x y p q : Nat} (edge : M.Lift x y)
    (base : Least M.tick x p) (ret : steps M.tick y q = y) : p ∣ q := by
  obtain ⟨_,_,_,_,j,a,_,cut,eq⟩ := edge
  have high := M.project_return cut ret
  rw [← M.driver_injective perm eq] at high
  have rot : steps M.tick (steps M.tick x a) (a*p-a) = x := by
    rw [← steps_add, Nat.add_sub_of_le (Nat.le_mul_of_pos_right a base.1), steps_mul base.2.1]
  apply period_dvd base (q := q)
  calc
    _ = steps M.tick (steps M.tick (steps M.tick x a) (a*p-a)) q := by rw [rot]
    _ = x := by rw [← steps_add, Nat.add_comm, steps_add, high, rot]

/-- Bounding the allowed periods bounds every periodic seed, with no
a priori bound on its number of bits. The bound here is existential. -/
theorem bounded_periods (perm : M.Separates) (k : Nat) :
    ∃ B, ∀ x p, 0 < p → p ≤ k → steps M.tick x p = x → x ≤ B := by
  classical
  induction k with
  | zero => exact ⟨0,fun _ _ h u _ => by omega⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨code,inj⟩ := M.record_injection perm (k+1) (by omega)
    let hit (i x : Nat) := steps M.tick x (k+1) = x ∧ (code x).val = i
    let representative (i : Nat) := if h : ∃ x, hit i x then Classical.choose h else 0
    obtain ⟨c,hc⟩ := SmallMachineBound.finite_max representative (2^(k+1))
    refine ⟨max b c,fun x p hp le ret => ?_⟩
    by_cases small : p ≤ k
    · exact Nat.le_trans (hb _ _ hp small ret) (Nat.le_max_left ..)
    · have e : p = k+1 := by omega
      subst p
      have good : ∃ y, hit (code x).val y := ⟨x,ret,rfl⟩
      have spec := Classical.choose_spec good
      have bound := hc _ (code x).isLt
      unfold representative at bound
      rw [dif_pos good, inj _ x spec.1 ret (Fin.ext spec.2)] at bound
      exact Nat.le_trans bound (Nat.le_max_right ..)

/-- An infinite sequence of positive boundary extensions must contain
arbitrarily large periods. -/
theorem tower_unbounded (perm : M.Separates) (x p : Nat → Nat)
    (edges : ∀ i, M.Lift (x i) (x (i+1)))
    (periods : ∀ i, Least M.tick (x i) (p i)) (k : Nat) : ∃ i, k < p i := by
  obtain ⟨B,hB⟩ := M.bounded_periods perm k
  have rise (i : Nat) : ∃ t, i < steps M.tick (x i) t := by
    induction i with
    | zero => exact ⟨0,(edges 0).2.1⟩
    | succ i ih =>
      obtain ⟨t,h⟩ := ih
      obtain ⟨s,e⟩ := M.lift_grows perm (edges i) t (by omega)
      exact ⟨s,by omega⟩
  obtain ⟨t,ht⟩ := rise B
  refine ⟨B, Nat.lt_of_not_ge fun le => Nat.not_lt.mpr (hB _ _ (periods B).1 le ?_) ht⟩
  rw [← steps_add, Nat.add_comm, steps_add, (periods B).2.1]

/-- Arbitrarily late in an infinite tower the period must grow by
a factor of at least two in one extension. -/
theorem tower_jumps (perm : M.Separates) (x p : Nat → Nat)
    (edges : ∀ i, M.Lift (x i) (x (i+1)))
    (periods : ∀ i, Least M.tick (x i) (p i)) (k : Nat) :
    ∃ i, k ≤ i ∧ 2*p i ≤ p (i+1) := by
  apply Classical.byContradiction
  intro no
  have bound (j : Nat) : p (k+j) ≤ p k := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      obtain ⟨m,hm⟩ := M.lift_period perm (edges (k+j)) (periods (k+j))
        (periods (k+j+1)).2.1
      have small : m < 2 := by
        exact Nat.lt_of_not_ge fun ge => no ⟨k+j,by omega,by
          rw [hm,Nat.mul_comm (p (k+j))]
          exact Nat.mul_le_mul_right _ ge⟩
      rw [← Nat.add_assoc,hm]
      have h := Nat.mul_le_mul_left (p (k+j)) (show m ≤ 1 by omega)
      rw [Nat.mul_one] at h
      exact Nat.le_trans h ih
  obtain ⟨j,hj⟩ := M.tower_unbounded perm (fun i => x (k+i)) (fun i => p (k+i))
    (fun i => edges (k+i)) (fun i => periods (k+i)) (p k)
  exact Nat.not_lt.mpr (bound j) hj

end ScannerDuality.Scanner
