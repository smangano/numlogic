import CollatzSpanBound

/-!
# A quadratic identity on a linear trajectory

Testing d² consecutive states suffices for the identity b(b−a)=0
when a and b are coordinates 0 and 1 of a d-dimensional linear system.
-/

namespace CollatzQuadratic

def Linear (d : Nat) (F : (Nat → Int) → (Nat → Int)) : Prop :=
  (∀ w z : Nat → Int, ∀ i < d, F (fun j => w j + z j) i = F w i + F z i) ∧
  (∀ a : Int, ∀ w : Nat → Int, ∀ i < d, F (fun j => a * w j) i = a * F w i) ∧
  (∀ w z : Nat → Int, (∀ j < d, w j = z j) → ∀ i < d, F w i = F z i)

private def power (F : (Nat → Int) → (Nat → Int)) : Nat → (Nat → Int) → (Nat → Int)
  | 0, w => w
  | n+1, w => F (power F n w)

private theorem linear_power {d : Nat} {F : (Nat → Int) → (Nat → Int)}
    (lin : Linear d F) (n : Nat) : Linear d (power F n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ eq => eq⟩
  | succ n ih =>
    obtain ⟨add, scale, limit⟩ := lin
    obtain ⟨add', scale', limit'⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro w z i hi
      rw [power, power, power, ← add _ _ i hi]
      exact limit _ _ (add' w z) i hi
    · intro a w i hi
      rw [power, power, ← scale _ _ i hi]
      exact limit _ _ (scale' a w) i hi
    · intro w z eq i hi
      rw [power, power]
      exact limit _ _ (limit' _ _ eq) i hi

private def square (d : Nat) (w : Nat → Int) (k : Nat) : Int :=
  w (k%d) * w (k/d)

/-- Evaluate a transition G on the rows and then the columns of a
flattened matrix. The two output entries give the quadratic test. -/
private def test (d : Nat) (G : (Nat → Int) → (Nat → Int)) (v : Nat → Int) : Int :=
  let row := fun j => G (fun k => v (j+d*k)) 1
  G row 1 - G row 0

private theorem test_linear {d : Nat} (hd : 1 < d) {G : (Nat → Int) → (Nat → Int)}
    (lin : Linear d G) :
    (∀ w z : Nat → Int, test d G (fun j => w j + z j) = test d G w + test d G z) ∧
    (∀ a : Int, ∀ w, test d G (fun j => a * w j) = a * test d G w) ∧
    (∀ w z, (∀ j < d*d, w j = z j) → test d G w = test d G z) := by
  obtain ⟨add, scale, limit⟩ := lin
  have hd0 : 0 < d := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro w z
    have inner (j : Nat) : G (fun k => w (j+d*k) + z (j+d*k)) 1 =
        G (fun k => w (j+d*k)) 1 + G (fun k => z (j+d*k)) 1 :=
      add (fun k => w (j+d*k)) (fun k => z (j+d*k)) _ hd
    unfold test
    simp only [inner]
    rw [add _ _ 1 hd, add _ _ 0 hd0]
    omega
  · intro a w
    have inner (j : Nat) : G (fun k => a * w (j+d*k)) 1 =
        a * G (fun k => w (j+d*k)) 1 :=
      scale a (fun k => w (j+d*k)) _ hd
    unfold test
    simp only [inner]
    rw [scale _ _ 1 hd, scale _ _ 0 hd0, Int.mul_sub]
  · intro w z eq
    have inner (j : Nat) (hj : j < d) : G (fun k => w (j+d*k)) 1 =
        G (fun k => z (j+d*k)) 1 := by
      apply limit _ _ _ 1 hd
      intro k hk
      apply eq
      have h := Nat.mul_le_mul_left d (show k+1 ≤ d by omega)
      rw [Nat.mul_succ] at h
      omega
    have both := limit (fun j => G (fun k => w (j+d*k)) 1)
      (fun j => G (fun k => z (j+d*k)) 1) inner
    unfold test
    dsimp only
    rw [both 1 hd, both 0 hd0]

private theorem square_test {d : Nat} (hd : 1 < d) {G : (Nat → Int) → (Nat → Int)}
    (lin : Linear d G) (w : Nat → Int) :
    test d G (square d w) = 0 ↔ G w 1 = 0 ∨ G w 1 = G w 0 := by
  obtain ⟨_, scale, limit⟩ := lin
  have hd0 : 0 < d := by omega
  have inner (j : Nat) (hj : j < d) :
      G (fun k => square d w (j+d*k)) 1 = G w 1 * w j := by
    rw [Int.mul_comm, ← scale _ _ 1 hd]
    apply limit _ _ _ 1 hd
    intro k _
    simp [square, Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj]
  have both (i : Nat) (hi : i < d) :
      G (fun j => G (fun k => square d w (j+d*k)) 1) i = G w 1 * G w i := by
    rw [← scale _ _ i hi]
    exact limit _ _ inner i hi
  unfold test
  dsimp only
  rw [both 1 hd, both 0 hd0, ← Int.mul_sub, Int.mul_eq_zero, Int.sub_eq_zero]

/-- If the first failed test has index n, applying the test after n−i
further steps separates the i-th squared state from its predecessors.
There are only d² coordinates, so the first d² successes suffice. -/
theorem quadratic (d : Nat) (hd : 1 < d) (F : (Nat → Int) → (Nat → Int))
    (lin : Linear d F) (u : Nat → Nat → Int) (step : ∀ i, u (i+1) = F (u i))
    (init : ∀ i < d*d, u i 1 = 0 ∨ u i 1 = u i 0) :
    ∀ i, u i 1 = 0 ∨ u i 1 = u i 0 := by
  have iter (k t : Nat) : power F t (u k) = u (k+t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [power, ih, Nat.add_succ, step]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Classical.byContradiction
    intro failure
    have size : n+1 ≤ d*d := by
      apply CollatzSpanBound.triangular (n+1) (d*d) (fun k => square d (u k))
      intro i hi
      have L := linear_power lin (n-i)
      obtain ⟨add, scale, limited⟩ := test_linear hd L
      refine ⟨test d (power F (n-i)), add, scale, limited, ?_, ?_⟩
      · intro k hk
        rw [square_test hd L, iter]
        exact ih (k+(n-i)) (by omega)
      · intro eq
        rw [square_test hd L, iter, show i+(n-i) = n by omega] at eq
        exact failure eq
    exact failure (init n size)

end CollatzQuadratic
