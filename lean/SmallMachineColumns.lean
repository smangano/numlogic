import SmallMachineSwitch

/-!
# Forced bit columns for the carry switch

Read a proposed periodic orbit one bit column at a time. The low
column specifies the word. Each subsequent column is uniquely forced.
The plain carry rule runs for k-1 columns, then the reset rule takes
over. A finite orbit exists exactly if this reaches the zero state.
-/

namespace SmallMachineColumns
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineSwitch

private def takeCarry (m : Nat) (c : State) (u : Nat) : State :=
  ⟨((3*(u%m)+c.val)/m)%3, by omega⟩

private theorem carry_val {m : Nat} (hm : 0 < m) (c : State) (u : Nat) :
    (takeCarry m c u).val = (3*(u%m)+c.val)/m := by
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hm]
  have := Nat.mod_lt u hm
  omega

/-- On an odd branch, d input bits still use the ordinary rule before
the carry reset takes effect. -/
def oddScan (d : Nat) (c : State) (u : Nat) :=
  3*u + c.val + 2*2^d * mask true (takeCarry (2^d) c u) (u/2^d)

private theorem split_mod {m : Nat} (hm : 0 < m) (u : Nat) (b : Bit) :
    (2*u+b.val)%(2*m) = 2*(u%m)+b.val := by
  have hi := Nat.mod_lt u hm
  have eq : 2*u+b.val = (2*(u%m)+b.val) + (2*m)*(u/m) := by
    rw [Nat.mul_assoc]
    have := Nat.mod_add_div u m
    omega
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem dest_eq (c : State) (b : Bit) :
    (dest false c b).val = (3*b.val+c.val)/2 ∧
    emit c b = (3*b.val+c.val)%2 := by
  revert c b
  decide

private theorem split_carry {m : Nat} (hm : 0 < m) (u : Nat) (c : State) (b : Bit) :
    takeCarry (2*m) c (2*u+b.val) = takeCarry m (dest false c b) u := by
  apply Fin.ext
  rw [carry_val (by omega), carry_val hm, split_mod hm, (dest_eq c b).1,
      ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem oddScan_step (d : Nat) (c : State) (u : Nat) (b : Bit) :
    oddScan d c (2*u+b.val) =
    emit c b + 2*oddScan (d-1) (dest (decide (d=0)) c b) u := by
  cases d with
  | zero =>
    have h (a : State) (v : Nat) : oddScan 0 a v = value true a v := by
      have t : takeCarry 1 a v = a := by
        apply Fin.ext
        rw [carry_val (by decide)]
        simp [Nat.mod_one]
      simp [oddScan, t, value]
    rw [h, show 0-1 = (0:Nat) by rfl, h, arithmetic]
    rfl
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, decide_false, oddScan,
      Nat.pow_succ', split_carry (Nat.two_pow_pos _)]
    rw [show (2*u+b.val)/(2*2^n) = u/2^n by
      rw [← Nat.div_div_eq_div_mul, show (2*u+b.val)/2 = u by omega]]
    have law := dest_eq c b
    rw [Nat.mul_assoc 2 (2*2^n), Nat.mul_assoc 2 (2^n)]
    omega

/-- The arithmetic definition in SmallMachineSwitch has exactly d
ordinary bits when the cutoff is 2^(d+1). -/
theorem odd_realized (d u : Nat) :
    step (2^(d+1)) (2*u+1) = oddScan d 2 u := by
  have hm := Nat.two_pow_pos d
  have tc : carry (2*2^d) (2*u+1) = takeCarry (2^d) 2 u := by
    have r := split_mod hm u 1
    change (2*u+1)%(2*2^d) = 2*(u%2^d)+1 at r
    apply Fin.ext
    rw [carry_val hm,carry,r]
    change _ = (3*(u%2^d)+2)/2^d
    have lt := Nat.mod_lt u hm
    split
    · exact (Nat.div_eq_of_lt (by omega)).symm
    · split
      · exact (Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)).symm
      · exact (Nat.div_eq_of_lt_le (k:=2) (by omega) (by omega)).symm
  rw [Nat.pow_succ', odd_step _ (by omega), tc, ← Nat.div_div_eq_div_mul (2*u+1),
      show (2*u+1)/2 = u by omega, oddScan]
  change _ = 3*u+2+_
  omega

/-- The row points to the next time in the proposed cycle. -/
def successor {p : Nat} (i : Fin p) : Fin p :=
  ⟨(i.val+1)%p,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

abbrev Word (p : Nat) := Fin p → Bit
abbrev Column (p : Nat) := Fin p → Bit × State

variable {p : Nat}

def initial (w : Word p) : Column p :=
  fun i => (w i, if w i = 1 then 2 else 0)

def scan (o : Bit) (d : Nat) (c : State) (u : Nat) :=
  if o = 1 then oddScan d c u else u

/-- The next row's current bit is the required output bit. -/
def force (o b : Bit) (c : State) : Bit :=
  if o = 1 then low (b.val+c.val) else b

def update (o : Bit) (jump : Bool) (c : State) (a : Bit) : State :=
  if o = 1 then dest jump c a else 0

def advance (w : Word p) (jump : Bool) (s : Column p) : Column p := fun i =>
  let a := force (w i) (s (successor i)).1 (s i).2
  (a,update (w i) jump (s i).2 a)

/-- Cyclic equations still to be solved above the current column. -/
def Tail (w : Word p) (d : Nat) (s : Column p) (x : Fin p → Nat) :=
  ∀ i, scan (w i) d (s i).2 (x i) =
    2*x (successor i) + (s (successor i)).1.val

/-- Integer realization of a prescribed parity word. A word containing
a one excludes the all-zero orbit. The cutoff is 2^(d+1). -/
def Realized (w : Word p) (d : Nat) :=
  ∃ x : Fin p → Nat, ∀ i, low (x i) = w i ∧
    step (2^(d+1)) (x i) = x (successor i)

private theorem starts (o : Bit) (d u : Nat) :
    step (2^(d+1)) (2*u+o.val) = scan o d (if o = 1 then 2 else 0) u := by
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) o with rfl|rfl
  · change step _ (2*u+0) = u
    rw [even_step _ (by omega)]
    omega
  · exact odd_realized _ _

theorem start_iff (w : Word p) (d : Nat) :
    Realized w d ↔ ∃ x, Tail w d (initial w) x := by
  constructor
  · rintro ⟨x,h⟩
    have e (i) : x i = 2*(x i/2)+(w i).val := by
      rw [← (h i).1]
      unfold low
      simp only
      omega
    refine ⟨fun i => x i/2, fun i => ?_⟩
    have r := (h i).2
    rw [e i, e (successor i), starts] at r
    exact r
  · rintro ⟨x,h⟩
    refine ⟨fun i => 2*x i+(w i).val, fun i => ?_⟩
    simp only [starts]
    refine ⟨Fin.ext ?_,h i⟩
    change (2*x i+(w i).val)%2 = _
    omega

private theorem solve_bit (o b a : Bit) (c : State) (d u v : Nat) :
    scan o d c (2*u+a.val) = 2*v+b.val ↔
    a = force o b c ∧
      scan o (d-1) (update o (decide (d=0)) c (force o b c)) u = v := by
  have iffbit : ∀ x y : Bit, ∀ q : State, emit q x = y.val ↔ x = force 1 y q := by
    decide
  rcases (by decide : ∀ z : Bit, z = 0 ∨ z = 1) o with rfl|rfl
  · change 2*u+a.val = 2*v+b.val ↔ a = b ∧ u = v
    rw [Fin.ext_iff]
    omega
  · simp only [scan, if_true, update, oddScan_step]
    have small : emit c a < 2 := Nat.mod_lt _ (by decide)
    constructor
    · intro e
      have t := (iffbit a b c).mp (by omega)
      refine ⟨t,?_⟩
      rw [← t]
      omega
    · rintro ⟨t,h⟩
      have r := (iffbit a b c).mpr t
      rw [t] at r ⊢
      rw [r,h,Nat.add_comm]

theorem tail_iff (w : Word p) (d : Nat) (s : Column p) (x : Fin p → Nat) :
    let t := advance w (decide (d=0)) s
    Tail w d s x ↔ (∀ i, low (x i) = (t i).1) ∧
      Tail w (d-1) t (fun i => x i/2) := by
  have row (i) := solve_bit (w i) (s (successor i)).1 (low (x i)) (s i).2
    d (x i/2) (x (successor i))
  have e (i) : 2*(x i/2)+(low (x i)).val = x i := by
    change 2*(x i/2)+x i%2 = _
    omega
  simp only [e] at row
  let t := advance w (decide (d=0)) s
  constructor
  · intro h
    have bits (i) : low (x i) = (t i).1 := ((row i).mp (h i)).1
    refine ⟨bits, fun i => ?_⟩
    change _ = 2*(x (successor i)/2)+(t (successor i)).1.val
    rw [← bits, e]
    exact ((row i).mp (h i)).2
  · rintro ⟨bits,g⟩ i
    apply (row i).mpr
    refine ⟨bits i,?_⟩
    have r := g i
    rw [← bits, e] at r
    exact r

theorem exists_iff (w : Word p) (d : Nat) (s : Column p) :
    (∃ x, Tail w d s x) ↔ ∃ y, Tail w (d-1) (advance w (decide (d=0)) s) y := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,((tail_iff _ _ _ _).mp h).2⟩
  · rintro ⟨y,h⟩
    let t := advance w (decide (d=0)) s
    let x := fun i => 2*y i+(t i).1.val
    have eq : (fun i => x i/2) = y := by
      funext i
      unfold x
      omega
    refine ⟨x,(tail_iff _ _ _ _).mpr ⟨fun i => Fin.ext ?_,?_⟩⟩
    · change (2*y i+(t i).1.val)%2 = (t i).1.val
      omega
    · rw [eq]
      exact h

private theorem uniform_bound : ∀ {n : Nat} (x : Fin n → Nat), ∃ B, ∀ i, x i < B := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x
    obtain ⟨b,h⟩ := ih (fun i => x i.succ)
    refine ⟨max b (x 0+1),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j => exact Nat.lt_of_lt_of_le (h j) (Nat.le_max_left _ _)

theorem tail_zero (w : Word p) (s : Column p) (x : Fin p → Nat)
    (h : Tail w 0 s x) :
    ∃ n, Nat.repeat (advance w true) n s = fun _ => (0,0) := by
  obtain ⟨B,bd⟩ := uniform_bound x
  induction B generalizing s x with
  | zero => exact ⟨0,by funext i; have := bd i; omega⟩
  | succ B ih =>
    have bits := (tail_iff _ _ _ _).mp h
    have rest : Tail w 0 (advance w true s) (fun i => x i/2) := bits.2
    by_cases hz : B = 0
    · subst B
      have clear (i) : x i = 0 := by have := bd i; omega
      refine ⟨1,?_⟩
      rw [Nat.repeat,Nat.repeat]
      funext i
      have zero (j) : (advance w true s j).1 = 0 := by
        have := bits.1 j
        rw [clear] at this
        exact this.symm
      refine Prod.ext (zero i) ?_
      have e := rest i
      simp only [zero,clear] at e
      by_cases p1 : w i = 1
      · simp [scan,p1,oddScan,mask] at e
        exact e
      · simp [advance,update,p1]
    · obtain ⟨n,done⟩ := ih _ _ rest (fun i => by have := bd i; omega)
      refine ⟨n+1,?_⟩
      have sh (m) : Nat.repeat (advance w true) (m+1) s =
          Nat.repeat (advance w true) m (advance w true s) := by
        induction m with
        | zero => rfl
        | succ m h' => rw [Nat.repeat,h']; rfl
      rw [sh,done]

theorem zero_tail (w : Word p) :
    Tail w 0 (fun _ => (0,0)) (fun _ => 0) := by
  intro i
  simp [scan, oddScan, mask]

theorem rep_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f (a+b) x = Nat.repeat f b (Nat.repeat f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,Nat.repeat,ih]; rfl

theorem tail_complete (w : Word p) (s : Column p) (n : Nat)
    (h : Nat.repeat (advance w true) n s = fun _ => (0,0)) :
    ∃ x, Tail w 0 s x := by
  induction n generalizing s with
  | zero =>
    rw [Nat.repeat] at h
    subst s
    exact ⟨_,zero_tail w⟩
  | succ n ih =>
    rw [Nat.add_comm,rep_add] at h
    exact (exists_iff w 0 s).mpr (ih _ h)

theorem strip (w : Word p) (s : Column p) (d : Nat) :
    (∃ x, Tail w d s x) ↔
      ∃ x, Tail w 0 (Nat.repeat (advance w false) d s) x := by
  induction d generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [exists_iff]
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, decide_false]
    rw [Nat.add_comm n 1,rep_add]
    exact ih _

/-- Both directions of the finite-integer/zero-tail correspondence. -/
theorem column_test (w : Word p) (d : Nat) :
    Realized w d ↔ ∃ n, Nat.repeat (advance w true) n
      (Nat.repeat (advance w false) d (initial w)) = fun _ => (0,0) := by
  rw [start_iff,strip]
  exact ⟨fun ⟨x,h⟩ => tail_zero _ _ x h, fun ⟨n,h⟩ => tail_complete _ _ n h⟩

end SmallMachineColumns
