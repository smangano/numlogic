import SmallMachine321Arithmetic

/-! # Machine 321 on base-four words over the digits 2 and 3 -/

namespace SmallMachine321
open SmallMachineSlow

inductive Digits : Nat → Prop where
  | zero : Digits 0
  | two {n : Nat} : Digits n → Digits (4*n+2)
  | three {n : Nat} : Digits n → Digits (4*n+3)

/-- Low digit first, with false for 2 and true for 3. -/
def encode : List Bool → Nat
  | [] => 0
  | false :: w => 4 * encode w + 2
  | true :: w => 4 * encode w + 3

theorem digits_iff {x : Nat} : Digits x ↔ ∃ w : List Bool, encode w = x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[], rfl⟩
    | two _ ih => obtain ⟨w,rfl⟩ := ih; exact ⟨false :: w, rfl⟩
    | three _ ih => obtain ⟨w,rfl⟩ := ih; exact ⟨true :: w, rfl⟩
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact .zero
    | cons b w ih => cases b; exact .two ih; exact .three ih

theorem tick_encode (w : List Bool) :
    tick 321 (encode w) = encode (w.map Bool.not) := by
  induction w with
  | nil => exact arithmetic.1
  | cons b w ih =>
    obtain ⟨_,_,two,three⟩ := arithmetic.2 (encode w)
    cases b <;> simp [encode,two,three,ih]

theorem Digits.step {x : Nat} (h : Digits x) : Digits (tick 321 x) := by
  obtain ⟨w,rfl⟩ := digits_iff.mp h
  exact digits_iff.mpr ⟨_,(tick_encode w).symm⟩

theorem Digits.twice {x : Nat} (h : Digits x) : tick 321 (tick 321 x) = x := by
  obtain ⟨w,rfl⟩ := digits_iff.mp h
  simp [tick_encode, List.map_map, Function.comp_def]

theorem Digits.ne {x : Nat} (h : Digits x) (hx : 0 < x) : tick 321 x ≠ x := by
  cases h with
  | zero => omega
  | @two n _ => rw [(arithmetic.2 n).2.2.1]; omega
  | @three n _ => rw [(arithmetic.2 n).2.2.2]; omega

theorem unbounded_representatives (n : Nat) : ∃ x > n, Digits x ∧ x % 4 = 2 := by
  induction n with
  | zero => exact ⟨2, by decide, .two .zero, rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,h,_⟩ := ih
    exact ⟨4*x+2, by omega, .two h, by omega⟩

theorem encode_injective : Function.Injective encode := by
  intro u v
  induction u generalizing v with
  | nil => cases v with
    | nil => simp
    | cons b v => cases b <;> simp [encode] <;> omega
  | cons b u ih =>
    cases v with
    | nil => cases b <;> simp [encode] <;> omega
    | cons c v =>
      cases b <;> cases c <;> simp [encode] <;>
        first | omega | exact fun h => ih (by omega)

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (words m).map (false :: ·) ++ (words m).map (true :: ·)

private theorem mem_words (m : Nat) (w : List Bool) : w ∈ words m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ m ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

/-- Pick the member with low digit 2 in each pair of m+1 digit words. -/
def representatives (m : Nat) := (words m).map (fun w => encode (false :: w))

theorem mem_representatives (m : Nat) (b : Bool) (w : List Bool) :
    encode (b :: w) ∈ representatives m ↔ b = false ∧ w.length = m := by
  simp [representatives, encode_injective.eq_iff, mem_words, eq_comm]
  exact and_comm

theorem one_representative (b : Bool) (w : List Bool) :
    encode (b :: w) ∈ representatives w.length ↔
      tick 321 (encode (b :: w)) ∉ representatives w.length := by
  cases b <;> simp [tick_encode, mem_representatives]

theorem representatives_count (m : Nat) :
    (representatives m).Nodup ∧ (representatives m).length = 2^m := by
  have spec : (words m).Nodup ∧ (words m).length = 2^m := by
    induction m with
    | zero => simp [words]
    | succ m ih =>
      rw [words, List.nodup_append, List.length_append, List.length_map, List.length_map,
        ih.2, Nat.pow_succ]
      refine ⟨⟨List.Pairwise.map _ (by simp) ih.1, List.Pairwise.map _ (by simp) ih.1, ?_⟩,
        by omega⟩
      simp
  refine ⟨List.Pairwise.map _ ?_ spec.1, by simp [representatives,spec.2]⟩
  simp [encode_injective.eq_iff]

end SmallMachine321
