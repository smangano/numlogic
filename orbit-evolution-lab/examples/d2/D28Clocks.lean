import OELClock

/-! D2.8 generated clock and cycle certificates.
A modulus dividing 1 is impossible since the clock has at least two phases.
The modulus theorems quantify over arbitrary functions. The bounded misses
and minimum reader sizes are separate exhaustive checks outside Lean. -/

open OELClock SmallMachineSlow
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Clock315Positive

def reader : Reader := ⟨[1, 2, 0, 3, 2, 2, 3, 3], [0, 0, 0, 1]⟩
def nodes : List Node := [
  ⟨1, 1, 0, 0, 0, false⟩,
  ⟨2, 2, 0, 0, 1, false⟩,
  ⟨1, 0, 1, 0, 0, false⟩,
  ⟨0, 3, 2, 2, 1, true⟩,
  ⟨0, 2, 1, 0, 0, true⟩,
  ⟨0, 2, 1, 0, 1, true⟩,
  ⟨0, 2, 3, 3, 1, true⟩,
  ⟨1, 3, 2, 2, 0, true⟩,
  ⟨2, 3, 2, 2, 1, true⟩,
  ⟨1, 2, 3, 3, 0, true⟩,
  ⟨2, 2, 0, 0, 1, true⟩,
  ⟨2, 2, 3, 3, 1, true⟩,
  ⟨0, 3, 2, 2, 0, true⟩,
  ⟨0, 2, 3, 3, 0, true⟩]

theorem accepted : Valid 315 2 false reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : 0 < x) :
    label reader (tick 315 x) = (label reader x + 1) % 2 :=
  accepted.law x hx

theorem cycle0 : Witness 315 false [2, 3] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 315 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock315Positive

namespace Clock315Moving

def reader : Reader := ⟨[1, 2, 0, 3, 2, 2, 3, 3], [0, 0, 0, 1]⟩
def nodes : List Node := [
  ⟨1, 1, 0, 0, 0, false⟩,
  ⟨2, 2, 0, 0, 1, false⟩,
  ⟨1, 0, 1, 0, 0, false⟩,
  ⟨0, 3, 2, 2, 1, true⟩,
  ⟨0, 2, 1, 0, 0, true⟩,
  ⟨0, 2, 1, 0, 1, true⟩,
  ⟨0, 2, 3, 3, 1, true⟩,
  ⟨1, 3, 2, 2, 0, true⟩,
  ⟨2, 3, 2, 2, 1, true⟩,
  ⟨1, 2, 3, 3, 0, true⟩,
  ⟨2, 2, 0, 0, 1, true⟩,
  ⟨2, 2, 3, 3, 1, true⟩,
  ⟨0, 3, 2, 2, 0, true⟩,
  ⟨0, 2, 3, 3, 0, true⟩]

theorem accepted : Valid 315 2 true reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : tick 315 x ≠ x) :
    label reader (tick 315 x) = (label reader x + 1) % 2 :=
  accepted.law x hx

theorem cycle0 : Witness 315 true [2, 3] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 315 x ≠ x → f (tick 315 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock315Moving

namespace Clock1494Positive

def reader : Reader := ⟨[1, 1, 2, 2, 0, 0], [0, 1, 2]⟩
def nodes : List Node := [
  ⟨0, 1, 0, 0, 0, false⟩,
  ⟨1, 1, 0, 0, 1, false⟩,
  ⟨0, 2, 1, 0, 0, false⟩,
  ⟨1, 2, 1, 1, 1, true⟩,
  ⟨2, 2, 1, 1, 0, false⟩,
  ⟨0, 2, 1, 0, 1, true⟩,
  ⟨0, 0, 2, 0, 0, false⟩,
  ⟨1, 0, 2, 2, 1, true⟩,
  ⟨2, 0, 2, 2, 0, true⟩,
  ⟨0, 0, 2, 1, 1, true⟩,
  ⟨0, 0, 2, 2, 0, true⟩,
  ⟨0, 0, 2, 1, 1, false⟩,
  ⟨0, 0, 2, 0, 0, true⟩,
  ⟨1, 1, 0, 0, 1, true⟩,
  ⟨2, 1, 0, 0, 0, true⟩,
  ⟨0, 1, 0, 2, 1, true⟩,
  ⟨0, 1, 0, 0, 0, true⟩,
  ⟨0, 1, 0, 1, 0, true⟩,
  ⟨0, 1, 0, 2, 0, true⟩,
  ⟨2, 2, 1, 1, 0, true⟩,
  ⟨0, 2, 1, 1, 0, true⟩,
  ⟨0, 2, 1, 2, 0, true⟩,
  ⟨0, 2, 1, 0, 0, true⟩,
  ⟨0, 0, 2, 1, 0, true⟩]

theorem accepted : Valid 1494 3 false reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : 0 < x) :
    label reader (tick 1494 x) = (label reader x + 1) % 3 :=
  accepted.law x hx

theorem cycle0 : Witness 1494 false [11, 28, 58] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 1494 x) = (f x + 1) % g) :
    g ∣ 3 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  exact h0

end Clock1494Positive

namespace Clock1494Moving

def reader : Reader := ⟨[1, 1, 2, 2, 0, 0], [0, 1, 2]⟩
def nodes : List Node := [
  ⟨0, 1, 0, 0, 0, false⟩,
  ⟨1, 1, 0, 0, 1, false⟩,
  ⟨0, 2, 1, 0, 0, false⟩,
  ⟨1, 2, 1, 1, 1, true⟩,
  ⟨2, 2, 1, 1, 0, false⟩,
  ⟨0, 2, 1, 0, 1, true⟩,
  ⟨0, 0, 2, 0, 0, false⟩,
  ⟨1, 0, 2, 2, 1, true⟩,
  ⟨2, 0, 2, 2, 0, true⟩,
  ⟨0, 0, 2, 1, 1, true⟩,
  ⟨0, 0, 2, 2, 0, true⟩,
  ⟨0, 0, 2, 1, 1, false⟩,
  ⟨0, 0, 2, 0, 0, true⟩,
  ⟨1, 1, 0, 0, 1, true⟩,
  ⟨2, 1, 0, 0, 0, true⟩,
  ⟨0, 1, 0, 2, 1, true⟩,
  ⟨0, 1, 0, 0, 0, true⟩,
  ⟨0, 1, 0, 1, 0, true⟩,
  ⟨0, 1, 0, 2, 0, true⟩,
  ⟨2, 2, 1, 1, 0, true⟩,
  ⟨0, 2, 1, 1, 0, true⟩,
  ⟨0, 2, 1, 2, 0, true⟩,
  ⟨0, 2, 1, 0, 0, true⟩,
  ⟨0, 0, 2, 1, 0, true⟩]

theorem accepted : Valid 1494 3 true reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : tick 1494 x ≠ x) :
    label reader (tick 1494 x) = (label reader x + 1) % 3 :=
  accepted.law x hx

theorem cycle0 : Witness 1494 true [11, 28, 58] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 1494 x ≠ x → f (tick 1494 x) = (f x + 1) % g) :
    g ∣ 3 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  exact h0

end Clock1494Moving

namespace Clock14031Positive

theorem cycle0 : Witness 14031 false [23, 57, 116] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 14031 x) = (f x + 1) % g) :
    g ∣ 3 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  exact h0

end Clock14031Positive

namespace Clock14031Moving

theorem cycle0 : Witness 14031 true [23, 57, 116] := by decide +kernel
theorem cycle1 : Witness 14031 true [0, 1] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 14031 x ≠ x → f (tick 14031 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  have h1 : g ∣ 2 := cycle1.dvd f g hg law
  exact Nat.dvd_gcd (h0) h1

end Clock14031Moving

namespace Clock1611Positive

theorem cycle0 : Witness 1611 false [2, 3] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 1611 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock1611Positive

namespace Clock1611Moving

theorem cycle0 : Witness 1611 true [2, 3] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 1611 x ≠ x → f (tick 1611 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock1611Moving

namespace Clock11286Positive

theorem cycle0 : Witness 11286 false [1] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 11286 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 1 := cycle0.dvd f g hg law
  exact h0

end Clock11286Positive

namespace Clock11286Moving

theorem cycle0 : Witness 11286 true [23, 26, 39, 50, 75, 112, 40, 60, 58] := by decide +kernel
theorem cycle1 : Witness 11286 true [8, 12, 18, 27] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 11286 x ≠ x → f (tick 11286 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 9 := cycle0.dvd f g hg law
  have h1 : g ∣ 4 := cycle1.dvd f g hg law
  exact Nat.dvd_gcd (h0) h1

end Clock11286Moving

namespace Clock20358Positive

theorem cycle0 : Witness 20358 false [1] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 20358 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 1 := cycle0.dvd f g hg law
  exact h0

end Clock20358Positive

namespace Clock20358Moving

theorem cycle0 : Witness 20358 true [18, 27] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 20358 x ≠ x → f (tick 20358 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock20358Moving

namespace Clock23643Positive

theorem cycle0 : Witness 23643 false [7] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 23643 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 1 := cycle0.dvd f g hg law
  exact h0

end Clock23643Positive

namespace Clock23643Moving

theorem cycle0 : Witness 23643 true [1, 2, 3] := by decide +kernel
theorem cycle1 : Witness 23643 true [35, 49, 74, 111] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 23643 x ≠ x → f (tick 23643 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  have h1 : g ∣ 4 := cycle1.dvd f g hg law
  exact Nat.dvd_gcd (h0) h1

end Clock23643Moving

namespace Clock28724Positive

theorem cycle0 : Witness 28724 false [3] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 28724 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 1 := cycle0.dvd f g hg law
  exact h0

end Clock28724Positive

namespace Clock28724Moving

theorem cycle0 : Witness 28724 true [92, 107, 159, 221, 298, 448, 161, 240, 233] := by decide +kernel
theorem cycle1 : Witness 28724 true [0, 1] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 28724 x ≠ x → f (tick 28724 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 9 := cycle0.dvd f g hg law
  have h1 : g ∣ 2 := cycle1.dvd f g hg law
  exact Nat.dvd_gcd (h0) h1

end Clock28724Moving

namespace Clock18015Positive

def reader : Reader := ⟨[1, 1, 2, 2, 0, 3, 1, 1], [0, 2, 0, 1]⟩
def nodes : List Node := [
  ⟨1, 1, 0, 0, 0, false⟩,
  ⟨1, 1, 0, 0, 1, false⟩,
  ⟨1, 2, 1, 0, 0, false⟩,
  ⟨2, 2, 1, 1, 1, true⟩,
  ⟨1, 2, 1, 0, 0, true⟩,
  ⟨2, 2, 1, 1, 1, false⟩,
  ⟨1, 0, 2, 0, 0, false⟩,
  ⟨2, 3, 2, 2, 1, true⟩,
  ⟨0, 0, 2, 2, 0, true⟩,
  ⟨1, 3, 2, 1, 1, true⟩,
  ⟨1, 0, 2, 0, 0, true⟩,
  ⟨0, 0, 2, 2, 0, false⟩,
  ⟨2, 1, 3, 3, 1, true⟩,
  ⟨0, 1, 3, 3, 0, true⟩,
  ⟨1, 1, 0, 2, 1, true⟩,
  ⟨1, 1, 3, 3, 0, true⟩,
  ⟨1, 1, 0, 1, 0, true⟩,
  ⟨1, 1, 0, 0, 0, true⟩,
  ⟨1, 1, 0, 2, 1, false⟩,
  ⟨0, 2, 1, 1, 0, true⟩,
  ⟨1, 2, 1, 3, 1, true⟩,
  ⟨1, 2, 1, 1, 0, true⟩,
  ⟨1, 2, 1, 2, 0, true⟩,
  ⟨1, 2, 1, 3, 0, true⟩,
  ⟨1, 0, 2, 2, 0, true⟩,
  ⟨1, 0, 2, 3, 0, true⟩,
  ⟨1, 0, 2, 1, 0, true⟩,
  ⟨1, 1, 0, 2, 0, true⟩,
  ⟨1, 1, 0, 3, 0, true⟩]

theorem accepted : Valid 18015 3 false reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : 0 < x) :
    label reader (tick 18015 x) = (label reader x + 1) % 3 :=
  accepted.law x hx

theorem cycle0 : Witness 18015 false [22, 57, 116] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 18015 x) = (f x + 1) % g) :
    g ∣ 3 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  exact h0

end Clock18015Positive

namespace Clock18015Moving

def reader : Reader := ⟨[1, 1, 2, 2, 0, 3, 1, 1], [0, 2, 0, 1]⟩
def nodes : List Node := [
  ⟨1, 1, 0, 0, 0, false⟩,
  ⟨1, 1, 0, 0, 1, false⟩,
  ⟨1, 2, 1, 0, 0, false⟩,
  ⟨2, 2, 1, 1, 1, true⟩,
  ⟨1, 2, 1, 0, 0, true⟩,
  ⟨2, 2, 1, 1, 1, false⟩,
  ⟨1, 0, 2, 0, 0, false⟩,
  ⟨2, 3, 2, 2, 1, true⟩,
  ⟨0, 0, 2, 2, 0, true⟩,
  ⟨1, 3, 2, 1, 1, true⟩,
  ⟨1, 0, 2, 0, 0, true⟩,
  ⟨0, 0, 2, 2, 0, false⟩,
  ⟨2, 1, 3, 3, 1, true⟩,
  ⟨0, 1, 3, 3, 0, true⟩,
  ⟨1, 1, 0, 2, 1, true⟩,
  ⟨1, 1, 3, 3, 0, true⟩,
  ⟨1, 1, 0, 1, 0, true⟩,
  ⟨1, 1, 0, 0, 0, true⟩,
  ⟨1, 1, 0, 2, 1, false⟩,
  ⟨0, 2, 1, 1, 0, true⟩,
  ⟨1, 2, 1, 3, 1, true⟩,
  ⟨1, 2, 1, 1, 0, true⟩,
  ⟨1, 2, 1, 2, 0, true⟩,
  ⟨1, 2, 1, 3, 0, true⟩,
  ⟨1, 0, 2, 2, 0, true⟩,
  ⟨1, 0, 2, 3, 0, true⟩,
  ⟨1, 0, 2, 1, 0, true⟩,
  ⟨1, 1, 0, 2, 0, true⟩,
  ⟨1, 1, 0, 3, 0, true⟩]

theorem accepted : Valid 18015 3 true reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : tick 18015 x ≠ x) :
    label reader (tick 18015 x) = (label reader x + 1) % 3 :=
  accepted.law x hx

theorem cycle0 : Witness 18015 true [22, 57, 116] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 18015 x ≠ x → f (tick 18015 x) = (f x + 1) % g) :
    g ∣ 3 := by
  have h0 : g ∣ 3 := cycle0.dvd f g hg law
  exact h0

end Clock18015Moving

namespace Clock28707Positive

theorem cycle0 : Witness 28707 false [1] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, 0 < x → f (tick 28707 x) = (f x + 1) % g) :
    g ∣ 1 := by
  have h0 : g ∣ 1 := cycle0.dvd f g hg law
  exact h0

end Clock28707Positive

namespace Clock28707Moving

theorem cycle0 : Witness 28707 true [4, 7] := by decide +kernel

theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)
    (law : ∀ x, tick 28707 x ≠ x → f (tick 28707 x) = (f x + 1) % g) :
    g ∣ 2 := by
  have h0 : g ∣ 2 := cycle0.dvd f g hg law
  exact h0

end Clock28707Moving
