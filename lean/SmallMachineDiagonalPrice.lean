import SmallMachineDiagonalOrbit
import SmallMachineDiagonalBound
import SmallMachineDiagonalSound
import SmallMachineDiagonal40374
import SmallMachineDiagonal13815

/-!
# Claude's diagonal window prices for 40374 and 13815

The integer prices have scale 10 and 28 respectively. Each is a sum of
local weights on a level, after skipping leading quiet cells. Both cycle
proofs use only the diagonal certificates and the actual scanner. Neither
imports the earlier priced automata.
-/
namespace SmallMachineDiagonal
open SmallMachineSlow SmallMachineBound

theorem price_trim (C : Cert) (ys : List Cell) :
    C.price 0 ys = C.price 0 (trim C.q ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases he : y = C.q
    · subst y
      rw [Cert.price]
      simpa [Cert.pay, push, skip, trim] using ih
    · simp [trim, he]

private theorem via_price (C : Cert) (ok : C.Valid) (pos : 0 < C.scale)
    (same : C.dst = C.src) (fix : mk (st C.c C.q) 0 = C.q) (silent : emit C.c C.q = 0)
    (enter : ∀ ys, language C.src C.q 0 (double C.c C.p (double C.c C.p ys))) :
    ∀ x, ∃ B, ∀ s, (trim C.q (level C.c x s)).length ≤ B := by
  apply bounded_levels C.c C.q fix silent C.p (language C.src C.q 0)
    (C.price 0) (512*C.scale : Nat) enter
  · intro ys hy
    have h := (ok.sound ys hy).1
    rwa [same] at h
  · intro ys hy
    exact Int.le_trans (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ pos)) (ok.sound ys hy).2.2
  · exact fun ys hy => (ok.sound ys hy).2.1

namespace Code40374

def Good := language Price.cert.src 0 0
def price := Price.cert.price 0

/-- Two double steps from the unrestricted language suffice on odd levels. -/
theorem entry (ys : List Cell) : Good (double 40374 true (double 40374 true ys)) :=
  (Entry.valid.sound _ (First.valid.sound ys (language_all _ _ _)).1).1

/-- For an n-bit seed, every odd level at least n + 3 is in the language. -/
theorem above_seed (x s : Nat) (small : x < 2^(s+1)) (par : odd s = true) :
    Good (level 40374 x (s+4)) := by
  have more : x < 2^(s+2+1) :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  have again : odd (s+2) = true := by simpa [odd] using par
  rw [level_double _ _ (s+2) more, again, level_double _ _ s small, par]
  exact entry _

theorem window_bound (ys : List Cell) (h : Good ys) :
    Good (double 40374 true ys) ∧ price (double 40374 true ys) ≤ price ys ∧
    ((10 * (trim 0 ys).length : Nat) : Int) ≤ price ys + 5120 :=
  Price.valid.sound ys h

theorem levels : ∀ x, ∃ B, ∀ s, (trim 0 (level 40374 x s)).length ≤ B :=
  via_price Price.cert Price.valid (by decide) rfl rfl rfl entry

theorem cycles : Cycles 40374 := cycles_of_levels 40374 (by decide) 0 rfl levels

end Code40374

namespace Code13815

def Good := language Price.cert.src 4 0
def price := Price.cert.price 0

/-- Even levels always end in the initial scanner state. In particular
their trimmed words cannot be empty, even for seed zero. -/
theorem nonempty (x t : Nat) : trim 4 (level 13815 x (2*t)) ≠ [] := by
  intro empty
  have cell := level_cell (c := 13815) (by decide) x (2*t) t (Nat.le_refl _)
  have h := before_trim (q := 4) (by rw [empty, level_size, List.length_nil]; omega) cell
  rw [Nat.sub_self, cursor] at h
  have := congrArg Fin.val h
  simp only [mk] at this
  omega

/-- The abstract empty word has successor [a]. Give it exactly that
price so the end check includes the root without any side condition. -/
theorem empty_price : double 13815 false [] = [0] ∧ price [] = 8928 ∧ price [0] = 8928 := by
  decide +kernel

/-- One double step from the unrestricted language suffices on even levels. -/
theorem entry (ys : List Cell) : Good (double 13815 false ys) :=
  (Entry.valid.sound ys (language_all _ _ _)).1

/-- For an n-bit seed, every even level at least n + 1 is in the language. -/
theorem above_seed (x s : Nat) (small : x < 2^(s+1)) (par : odd s = false) :
    Good (level 13815 x (s+2)) := by
  rw [level_double _ _ s small, par]
  exact entry _

theorem window_bound (ys : List Cell) (h : Good ys) :
    Good (double 13815 false ys) ∧ price (double 13815 false ys) ≤ price ys ∧
    ((28 * (trim 4 ys).length : Nat) : Int) ≤ price ys + 14336 :=
  Price.valid.sound ys h

theorem levels : ∀ x, ∃ B, ∀ s, (trim 4 (level 13815 x s)).length ≤ B :=
  via_price Price.cert Price.valid (by decide) rfl rfl rfl (fun ys => entry (double 13815 false ys))

theorem cycles : Cycles 13815 := cycles_of_levels 13815 (by decide) 4 rfl levels

end Code13815
end SmallMachineDiagonal
