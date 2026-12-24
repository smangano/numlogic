import Std

/-!
# A one-counter reader for the marked countdown

`some b` is a bit, low bit first. The single `none` marks the number of
remaining ticks. Before it, count zeros. Afterwards, spend one unit per
one. The finite control remembers whether the high part is empty or ends
in one, so it rejects redundant high zeros. A missing or repeated marker
also causes rejection.
-/

namespace CountdownCounter

/-- After the marker. The flag says whether stopping here is legal. -/
def high : Nat → Bool → List (Option Bool) → Bool
  | _, ok, [] => ok
  | _, _, none :: _ => false
  | n, _, some false :: w => high n false w
  | 0, _, some true :: _ => false
  | n+1, _, some true :: w => high n true w

/-- Before the marker. Each zero buys one place for a later one. -/
def low : Nat → List (Option Bool) → Bool
  | _, [] => false
  | n, none :: w => high n true w
  | n, some false :: w => low (n+1) w
  | n, some true :: w => low n w

def accepts (w : List (Option Bool)) : Prop := low 0 w = true

private theorem high_spec (hi : List Bool) (n : Nat) (ok : Bool) :
    high n ok (hi.map some) = true ↔
      hi.getLast?.getD ok = true ∧ hi.count true ≤ n := by
  induction hi generalizing n ok with
  | nil => simp [high]
  | cons b hi ih =>
    cases b <;> cases n <;> simp [high, ih, List.getLast?_cons]

private theorem low_spec (lo hi : List Bool) (n : Nat) :
    low n (lo.map some ++ none :: hi.map some) = true ↔
      (hi = [] ∨ hi.getLast? = some true) ∧ (lo ++ hi).count true ≤ n + lo.length := by
  induction lo generalizing n with
  | nil =>
    simp only [List.map_nil, List.nil_append, low, high_spec, List.length_nil, Nat.add_zero]
    cases hi <;> simp [List.getLast?_cons]
  | cons b lo ih =>
    cases b <;> simp [low, ih] <;> omega

/-- On a marked word the counter checks both the high-part format and
the bound on the total number of ones. -/
theorem accepts_marked (lo hi : List Bool) :
    accepts (lo.map some ++ none :: hi.map some) ↔
      (hi = [] ∨ hi.getLast? = some true) ∧ (lo ++ hi).count true ≤ lo.length := by
  simpa [accepts] using low_spec lo hi 0

private theorem high_bits (w : List (Option Bool)) (n : Nat) (ok : Bool)
    (h : high n ok w = true) : ∃ hi : List Bool, w = hi.map some := by
  induction w generalizing n ok with
  | nil => exact ⟨[], rfl⟩
  | cons letter w ih =>
    cases letter with
    | none => simp [high] at h
    | some b =>
      cases b <;> cases n <;> simp [high] at h
      all_goals
        obtain ⟨hi, rfl⟩ := ih _ _ h
        exact ⟨_ :: hi, rfl⟩

private theorem low_split (w : List (Option Bool)) (n : Nat)
    (h : low n w = true) : ∃ lo hi : List Bool, w = lo.map some ++ none :: hi.map some := by
  induction w generalizing n with
  | nil => simp [low] at h
  | cons letter w ih =>
    cases letter with
    | none =>
      obtain ⟨hi, rfl⟩ := high_bits w n true h
      exact ⟨[], hi, rfl⟩
    | some b =>
      cases b <;> simp only [low] at h
      all_goals
        obtain ⟨lo, hi, rfl⟩ := ih _ h
        exact ⟨_ :: lo, hi, rfl⟩

/-- Exact language on arbitrary inputs, including malformed words. -/
theorem accepts_iff (w : List (Option Bool)) :
    accepts w ↔ ∃ lo hi : List Bool, w = lo.map some ++ none :: hi.map some ∧
      (hi = [] ∨ hi.getLast? = some true) ∧ (lo ++ hi).count true ≤ lo.length := by
  constructor
  · intro h
    obtain ⟨lo, hi, rfl⟩ := low_split w 0 h
    exact ⟨lo, hi, rfl, (accepts_marked lo hi).mp h⟩
  · rintro ⟨lo, hi, rfl, h⟩
    exact (accepts_marked lo hi).mpr h

end CountdownCounter
