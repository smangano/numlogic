import SmallMachineSlow

/-!
# Reversing the scan to prove escape

Suppose the six rows have distinct (next state, output bit) pairs and
the three zero-input scans are distinct. Then the full output recovers
the entire input together with its initial state, by induction from the
high end. After dropping wire zero, only two of the three states can
start the remaining scan. The zero-input scan from the unused state is
therefore missing from the image. If the two branches have different
states, the tick is injective and the missing value starts a fresh orbit.
-/

namespace SmallMachineInjective

open SmallMachineSlow

/-- The witness `unused` identifies the omitted value `flush c unused`. -/
def Certificate (c : Nat) (unused : State) : Prop :=
  Flushes c ∧
  (∀ q r : State, flush c q = flush c r → q = r) ∧
  (∀ (q r : State) (b d : Bit),
    next c q b = next c r d → out c q b = out c r d → q = r ∧ b = d) ∧
  (∀ b d : Bit, next c 0 b = next c 0 d → b = d) ∧
  (∀ b : Bit, next c 0 b ≠ unused)

instance (c : Nat) (unused : State) : Decidable (Certificate c unused) := by
  unfold Certificate
  infer_instance

variable {c : Nat} {unused : State}

theorem Certificate.reverse (h : Certificate c unused) (q r : State) (x y : Nat)
    (eq : scan c q x = scan c r y) : q = r ∧ x = y := by
  by_cases hz : x+y = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    rw [hx, hy, scan_zero, scan_zero] at eq
    exact ⟨h.2.1 _ _ eq, hx.trans hy.symm⟩
  · rw [scan_step h.1 q x, scan_step h.1 r y] at eq
    have hx : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have hy : out c r (low y) < 2 := Nat.mod_lt _ (by decide)
    obtain ⟨state, upper⟩ := h.reverse (next c q (low x)) (next c r (low y))
      (x/2) (y/2) (by omega)
    obtain ⟨same, bit⟩ := h.2.2.1 q r (low x) (low y) state (by omega)
    have lo : x % 2 = y % 2 := congrArg Fin.val bit
    exact ⟨same, by omega⟩
termination_by x+y
decreasing_by omega

theorem Certificate.injective (h : Certificate c unused) (x y : Nat)
    (eq : tick c x = tick c y) : x = y := by
  rw [tick_step h.1, tick_step h.1] at eq
  obtain ⟨state, upper⟩ := h.reverse _ _ _ _ eq
  have bit := h.2.2.2.1 _ _ state
  have lo : x % 2 = y % 2 := congrArg Fin.val bit
  omega

theorem Certificate.omits (h : Certificate c unused) (x : Nat) :
    tick c x ≠ flush c unused := by
  rw [tick_step h.1, ← scan_zero]
  exact fun eq => h.2.2.2.2 _ (h.reverse _ _ _ _ eq).1

theorem Certificate.noRepeat (h : Certificate c unused) :
    NoRepeat c (flush c unused) := by
  intro i
  induction i with
  | zero =>
    rintro (_ | j) hj
    · omega
    · rw [run, run]
      exact Ne.symm (h.omits _)
  | succ i ih =>
    rintro (_ | j) hj
    · omega
    · rw [run, run]
      exact fun eq => ih j (by omega) (h.injective _ _ eq)

theorem Certificate.escapes (h : Certificate c unused) :
    Escapes c (flush c unused) := h.noRepeat.escapes

theorem escape_8955 : Escapes 8955 1 :=
  (show Certificate 8955 0 by decide).escapes

theorem escape_13575 : Escapes 13575 0 :=
  (show Certificate 13575 2 by decide).escapes

theorem escape_18090 : Escapes 18090 1 :=
  (show Certificate 18090 2 by decide).escapes

theorem escape_33030 : Escapes 33030 1 :=
  (show Certificate 33030 2 by decide).escapes

theorem escape_33555 : Escapes 33555 3 :=
  (show Certificate 33555 2 by decide).escapes

end SmallMachineInjective
