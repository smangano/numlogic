import SmallMachineToy

/-!
# Minimality and rigidity of table 39627

An arbitrary finite-input-preserving scan is specified by its rows and
their action on natural numbers. No accessibility or numbering convention
is imposed on its states. The two transitions out of the start state
supply the state names used in the three-state decoder.
-/

namespace SmallMachineToyMinimal
open SmallMachineSlow

structure Machine (n : Nat) where
  start : Fin n
  dest : Fin n → Bit → Fin n
  emit : Fin n → Bit → Nat
  bit : ∀ q b, emit q b < 2
  value : Fin n → Nat → Nat
  step : ∀ q b x, value q (2*x + b.val) = emit q b + 2*value (dest q b) x

variable {n : Nat} (m : Machine n)

def Machine.tick (x : Nat) := m.value m.start x / 2
def Machine.I := m.dest m.start 0
def Machine.B := m.dest m.start 1

/-- The decoder gives a three-state witness in this model. -/
def toy : Machine 3 where
  start := 0
  dest := next 39627
  emit := out 39627
  bit := fun _ _ => Nat.mod_lt _ (by decide)
  value := scan 39627
  step := by
    intro q b x
    have lo : low (2*x+b.val) = b := by
      apply Fin.ext
      change (2*x+b.val)%2 = b.val
      omega
    rw [scan_step SmallMachineToy.flushes, lo, show (2*x+b.val)/2 = x by omega]

theorem toy_spec :
    (∀ x, toy.tick (2*x) = x) ∧ toy.tick 1 = 2 ∧ toy.tick 3 = 5 ∧ toy.tick 5 = 8 := by
  refine ⟨SmallMachineToy.even, SmallMachineToy.cycle.1, ?_, ?_⟩ <;> decide +kernel

theorem branch (b : Bit) (x : Nat) :
    m.tick (2*x+b.val) = m.value (m.dest m.start b) x := by
  unfold Machine.tick
  rw [m.step]
  have := m.bit m.start b
  omega

theorem identity (halves : ∀ x, m.tick (2*x) = x) (x : Nat) :
    m.value m.I x = x := (branch m 0 x).symm.trans (halves x)

/-- The states seen just after reading 0, 1 and then 10 (low bit first)
give three distinct values on an all-zero tail. -/
theorem minimal (zero : m.tick 0 = 0) (one : m.tick 1 = 2) : 3 ≤ n := by
  have i : m.value m.I 0 = 0 := (branch m 0 0).symm.trans zero
  have b : m.value m.B 0 = 2 := (branch m 1 0).symm.trans one
  let d := m.dest m.B 0
  have v : m.value d 0 = 1 := by
    have step : m.value m.B 0 = m.emit m.B 0 + 2*m.value d 0 := m.step m.B 0 0
    have := m.bit m.B 0
    omega
  have bi : m.B ≠ m.I := fun h => by rw [h] at b; omega
  have bd : m.B ≠ d := fun h => by rw [h] at b; omega
  have id : m.I ≠ d := fun h => by rw [h] at i; omega
  omega

/-- A renaming into any candidate's numbering. -/
def name (q : State) : Fin n := if q = 0 then m.start else if q = 1 then m.I else m.B

theorem rigid (small : n ≤ 3) (half : ∀ x, m.tick (2*x) = x)
    (one : m.tick 1 = 2) (three : m.tick 3 = 5) (five : m.tick 5 = 8) :
    n = 3 ∧ Function.Injective (name m) ∧ Function.Surjective (name m) ∧
      ∀ q b, m.dest (name m q) b = name m (next 39627 q b) ∧
        m.emit (name m q) b = out 39627 q b := by
  have i := identity m half
  have b0 : m.value m.B 0 = 2 := (branch m 1 0).symm.trans one
  have b1 : m.value m.B 1 = 5 := (branch m 1 1).symm.trans three
  have b2 : m.value m.B 2 = 8 := (branch m 1 2).symm.trans five
  have a0 : m.value m.start 0 = m.emit m.start 0 := by
    have e : m.value m.start 0 = m.emit m.start 0 + 2*m.value m.I 0 := m.step m.start 0 0
    rw [i] at e
    omega
  have a1 : m.value m.start 1 = m.emit m.start 1 + 2*m.value m.B 0 := m.step m.start 1 0
  have bitA := m.bit m.start 0
  have ai : m.start ≠ m.I := fun h => by rw [h,i] at a1; omega
  have ab : m.start ≠ m.B := fun h => by rw [← h] at b0; omega
  have ib : m.I ≠ m.B := fun h => by rw [← h,i] at b0; omega
  have all (q : Fin n) : q = m.start ∨ q = m.I ∨ q = m.B := by omega
  have bitB := m.bit m.B 0
  have s0 : m.value m.B 0 = m.emit m.B 0 + 2*m.value (m.dest m.B 0) 0 := m.step m.B 0 0
  have ba : m.dest m.B 0 = m.start := by
    rcases all (m.dest m.B 0) with h|h|h
    · exact h
    · rw [h,i] at s0; omega
    · rw [h] at s0; omega
  rw [ba] at s0
  have s2 : m.value m.B 2 = m.emit m.B 0 + 2*m.value (m.dest m.B 0) 1 := m.step m.B 0 1
  rw [ba] at s2
  have by_value (q : Fin n) (z : m.value q 0 = 0) : q = m.I := by
    rcases all q with h|h|h
    · rw [h] at z; omega
    · exact h
    · rw [h] at z; omega
  have copyrow (b : Bit) : m.dest m.I b = m.I ∧ m.emit m.I b = b.val := by
    have e := m.step m.I b 0
    rw [i] at e
    have := m.bit m.I b
    exact ⟨by_value _ (by omega), by omega⟩
  have s1 : m.value m.B 1 = m.emit m.B 1 + 2*m.value (m.dest m.B 1) 0 := m.step m.B 1 0
  have bitB1 := m.bit m.B 1
  have bb : m.dest m.B 1 = m.B := by
    rcases all (m.dest m.B 1) with h|h|h
    · rw [h] at s1; omega
    · rw [h,i] at s1; omega
    · exact h
  rw [bb] at s1
  have names : ∀ q : State, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  refine ⟨Nat.le_antisymm small (minimal m (half 0) one), ?_, ?_, ?_⟩
  · intro x y e
    rcases names x with rfl|rfl|rfl <;> rcases names y with rfl|rfl|rfl <;>
      simp_all [name,Ne.symm ai,Ne.symm ab,Ne.symm ib]
  · intro q
    rcases all q with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · intro q b
    rcases names q with rfl|rfl|rfl
    · rcases (show b = 0 ∨ b = 1 from (by decide : ∀ t : Bit, t = 0 ∨ t = 1) b)
        with rfl|rfl
      · exact ⟨rfl, show m.emit m.start 0 = 1 by omega⟩
      · exact ⟨rfl, show m.emit m.start 1 = 0 by omega⟩
    · have table : ∀ b, next 39627 1 b = 1 ∧ out 39627 1 b = b.val := by decide
      rw [(table b).1, (table b).2]
      exact copyrow b
    · rcases (show b = 0 ∨ b = 1 from (by decide : ∀ t : Bit, t = 0 ∨ t = 1) b)
        with rfl|rfl
      · exact ⟨ba, show m.emit m.B 0 = 0 by omega⟩
      · exact ⟨bb, show m.emit m.B 1 = 1 by omega⟩

/-! ## Growth on every odd input costs at least five states -/

private def Expands (q : Fin n) := ∀ x, 2*x ≤ m.value q x

private theorem follow_zero {q : Fin n} (hq : Expands m q) :
    Expands m (m.dest q 0) := by
  intro x
  have e : m.value q (2*x) = m.emit q 0 + 2*m.value (m.dest q 0) x := m.step q 0 x
  have := m.bit q 0
  have := hq (2*x)
  omega

/-- After an odd input bit the scan and its next two zero successors
all expand. Their values on zero strictly decrease. Neither the start
nor the identity state expands. -/
theorem five_states (half : ∀ x, m.tick (2*x) = x)
    (grow : ∀ x, 2*x+1 < m.tick (2*x+1)) : 5 ≤ n := by
  let d := m.dest m.B 0
  let e := m.dest d 0
  have branch_gt (x : Nat) : 2*x+1 < m.value m.B x := by
    rw [← show m.tick (2*x+1) = m.value m.B x from branch m 1 x]
    exact grow x
  have expandB : Expands m m.B := fun x => Nat.le_of_lt (Nat.lt_trans
    (Nat.lt_succ_self _) (branch_gt x))
  have expandD : Expands m d := follow_zero m expandB
  have expandE : Expands m e := follow_zero m expandD
  have smallI : m.value m.I 1 = 1 := identity m half 1
  have start2 : m.value m.start 2 = m.emit m.start 0 + 2*m.value m.I 1 :=
    m.step m.start 0 1
  have not_start (q : Fin n) (hq : Expands m q) : q ≠ m.start := by
    intro eq
    rw [eq] at hq
    have := hq 2
    have := m.bit m.start 0
    omega
  have not_copy (q : Fin n) (hq : Expands m q) : q ≠ m.I := by
    intro eq
    rw [eq] at hq
    have := hq 1
    omega
  have distinct : m.start ≠ m.I := by
    intro h
    have := identity m half 3
    rw [← h] at this
    have g := grow 1
    change 3 < m.value m.start 3 / 2 at g
    omega
  have chain : m.value e 0 < m.value d 0 ∧ m.value d 0 < m.value m.B 0 := by
    have b0 : m.value m.B 0 = m.emit m.B 0 + 2*m.value d 0 := m.step m.B 0 0
    have d0 : m.value d 0 = m.emit d 0 + 2*m.value e 0 := m.step d 0 0
    have := m.bit m.B 0
    have := branch_gt 0
    omega
  have ed : e ≠ d := by intro h; rw [h] at chain; omega
  have eb : e ≠ m.B := by intro h; rw [h] at chain; omega
  have db : d ≠ m.B := by intro h; rw [h] at chain; omega
  have := not_start _ expandB
  have := not_start _ expandD
  have := not_start _ expandE
  have := not_copy _ expandB
  have := not_copy _ expandD
  have := not_copy _ expandE
  omega

end SmallMachineToyMinimal
