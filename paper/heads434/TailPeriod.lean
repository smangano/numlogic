import TailPump
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose

/-!
# Shortening unary output at a quadratic threshold

Divide the output into blocks of q symbols. At most one block per input
symbol can move the first head. Every other block can be shortened
independently. Among d such savings, some nonempty consecutive group
has total divisible by d, by comparing the d+1 partial sums modulo d.
-/

namespace SmallMachineRank.Tail
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t : Fin q} {x : List Bool} {b v d n : ℕ}

private abbrev word (a : ℕ) := List.replicate a true

private theorem collision (f : Fin (n+1) → Fin n) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | gt
  · exact ⟨i,j,lt,eq⟩
  · exact ⟨j,i,gt,eq.symm⟩

/-- Equal states at two cuts permit deleting the intervening output. -/
private theorem reduce_block (p : Path D s [] (word q) v t) :
    ∃ m r, m < q ∧ Path D s [] (word m) r t := by
  have cuts (j : Fin (q+1)) : ∃ u l r,
      Path D s [] (word j.val) l u ∧ Path D u [] (word (q-j.val)) r t := by
    obtain ⟨u,y,z,l,r,eq,_,left,right⟩ := split_output p
      (y₁ := word j.val) (y₂ := word (q-j.val))
      (by dsimp [word]; rw [← List.replicate_add,Nat.add_sub_of_le (by omega)])
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨u,l,r,left,right⟩
  choose u l r cut using cuts
  obtain ⟨i,j,lt,eq⟩ := collision u
  have left := (cut i).1
  rw [eq] at left
  refine ⟨i.val + (q-j.val),l i + r j,by omega,?_⟩
  rw [word,List.replicate_add]
  exact Heads.append left (cut j).2

/-- The differences f(j) - f(i) are the savings available by shortening
precisely blocks i+1 through j among the chosen blocks. -/
private theorem savings (p : Path D s x (word b) v t) (big : q*(x.length+n) ≤ b) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ (∀ i j, i < j → f i < f j) ∧
      ∀ i j, i ≤ j → j ≤ n → ∃ c r, c + f j = b + f i ∧ Path D s x (word c) r t := by
  induction b using Nat.strong_induction_on generalizing s x v n with
  | h b ih =>
    cases n with
    | zero =>
      refine ⟨id,rfl,fun _ _ h => h,?_⟩
      intro i j le top
      exact ⟨b,v,by simp [show i = j by omega],p⟩
    | succ n =>
      have pos : 0 < q := Nat.zero_lt_of_lt s.isLt
      rw [← Nat.add_assoc,Nat.mul_succ] at big
      obtain ⟨u,y,z,l,r,eq,_,left,right⟩ := split_output p
        (y₁ := word q) (y₂ := word (b-q))
        (by dsimp [word]; rw [← List.replicate_add,Nat.add_sub_of_le (by omega)])
      by_cases empty : y = []
      · subst y
        rw [List.nil_append] at eq
        subst z
        obtain ⟨m,w,lt,small⟩ := reduce_block left
        obtain ⟨f,h0,mono,sub⟩ := ih (b-q) (by omega) (n := n) right (by omega)
        let g : ℕ → ℕ
          | 0 => 0
          | i+1 => q-m + f i
        refine ⟨g,rfl,?_,?_⟩
        · intro i j hij
          cases i with
          | zero => cases j <;> simp only [g] <;> omega
          | succ i =>
            cases j with
            | zero => omega
            | succ j => exact Nat.add_lt_add_left (mono i j (by omega)) _
        intro i j le top
        cases j with
        | zero => exact ⟨b,v,by rw [show i = 0 by omega],p⟩
        | succ j =>
          cases i with
          | zero =>
            obtain ⟨c,k,h,path⟩ := sub 0 j (by omega) (by omega)
            refine ⟨m+c,w+k,by simp only [g]; omega,?_⟩
            rw [word,List.replicate_add]
            exact Heads.append small path
          | succ i =>
            obtain ⟨c,k,h,path⟩ := sub i j (by omega) (by omega)
            refine ⟨q+c,l+k,by simp only [g]; omega,?_⟩
            rw [word,List.replicate_add]
            exact Heads.append left path
      · have len := List.length_pos_iff.mpr empty
        have cap : z.length + (n+1) ≤ x.length + n := by
          rw [eq,List.length_append]
          omega
        have := Nat.mul_le_mul_left q cap
        obtain ⟨f,h0,mono,sub⟩ := ih (b-q) (by omega) (n := n+1) right (by omega)
        refine ⟨f,h0,mono,?_⟩
        intro i j le top
        obtain ⟨c,k,h,path⟩ := sub i j le top
        refine ⟨q+c,l+k,by omega,?_⟩
        rw [eq,word,List.replicate_add]
        exact Heads.append left path

private theorem compress (p : Path D s x (word b) v t) (hd : 0 < d) :
    ∃ c r, c < q*(x.length+d) ∧ c ≡ b [MOD d] ∧ Path D s x (word c) r t := by
  induction b using Nat.strong_induction_on generalizing v with
  | h b ih =>
    by_cases big : q*(x.length+d) ≤ b
    · obtain ⟨f,_,mono,sub⟩ := savings p big
      let color (i : Fin (d+1)) : Fin d := ⟨f i.val % d,Nat.mod_lt _ hd⟩
      obtain ⟨i,j,lt,eq⟩ := collision color
      have congr : f i.val ≡ f j.val [MOD d] := congrArg Fin.val eq
      obtain ⟨c,k,h,path⟩ := sub i.val j.val lt.le (by omega)
      have := mono _ _ lt
      have residue : c ≡ b [MOD d] := congr.symm.add_right_cancel (by rw [h])
      obtain ⟨a,r,cap,res,short⟩ := ih c (by omega) path
      exact ⟨a,r,cap,res.trans residue,short⟩
    · exact ⟨b,v,by omega,Nat.ModEq.refl _,p⟩

/-- Reserve the first block with no input moves for pumping. Each earlier
block consumes at least one input symbol and reduces the budget by q. -/
private theorem period {a e : ℕ} (large : q*(x.length+q)+q ≤ a)
    (div : ∀ d, 0 < d → d ≤ q → d ∣ e) (p : Path D s x (word (a+e)) v t) :
    ∃ r, Path D s x (word a) r t := by
  induction a using Nat.strong_induction_on generalizing s x v with
  | h a ih =>
    have pos : 0 < q := Nat.zero_lt_of_lt s.isLt
    obtain ⟨u,y,z,l,r,eq,_,left,right⟩ := split_output p
      (y₁ := word q) (y₂ := word (a-q+e))
      (by dsimp [word]; rw [← List.replicate_add,show q+(a-q+e) = a+e by omega])
    by_cases empty : y = []
    · subst y
      rw [List.nil_append] at eq
      subst z
      obtain ⟨d,hd,dq,pump⟩ := small_pump (by simp) left
      obtain ⟨c,w,cap,res,short⟩ := compress right hd
      have := Nat.mul_le_mul_left q (Nat.add_le_add_left dq x.length)
      have zero : e ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (div d hd dq)
      have congr : c ≡ a-q [MOD d] := res.trans (by simpa using zero.add_left (a-q))
      obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : c ≤ a-q)).mp congr
      obtain ⟨m,grown⟩ := pump k
      have both := Heads.append grown short
      rw [List.nil_append,word,← List.replicate_add,Nat.mul_comm k d,
        show q+d*k+c = a by omega] at both
      exact ⟨_,both⟩
    · have len := List.length_pos_iff.mpr empty
      have cap : z.length+q+1 ≤ x.length+q := by
        rw [eq,List.length_append]
        omega
      have bound := Nat.mul_le_mul_left q cap
      rw [Nat.mul_succ] at bound
      obtain ⟨w,short⟩ := ih (a-q) (by omega) (x := z) (by omega) right
      have both := Heads.append left short
      rw [← eq,word,← List.replicate_add,Nat.add_sub_of_le (by omega)] at both
      exact ⟨_,both⟩

/-- With fewer than q input bits left, an aligned output extension can
be removed once the unextended output has at least 2q² symbols. -/
theorem quadratic_period (D : Reader q) :
    ∀ (a e i : ℕ), 2*q^2 ≤ a → (∀ d, 0 < d → d ≤ q → d ∣ e) → i < q →
      ∀ (s t : Fin q) (v : ℕ),
        Path D s (List.replicate i true) (List.replicate (a+e) true) v t →
        ∃ r, Path D s (List.replicate i true) (List.replicate a true) r t := by
  intro a e i large div short s t v path
  refine period ?_ div path
  rw [List.length_replicate,← Nat.mul_succ]
  have cap := Nat.mul_le_mul_left q (show i+q+1 ≤ q+q by omega)
  rw [Nat.mul_add q q q,← pow_two,← two_mul] at cap
  exact cap.trans large

/-- Original cubic version retained for callers of the first proof. -/
theorem uniform_period (D : Reader q) :
    ∀ (a e i : ℕ), q^2 + q^3 ≤ a → (∀ d, 0 < d → d ≤ q → d ∣ e) → i < q →
      ∀ (s t : Fin q) (v : ℕ),
        Path D s (List.replicate i true) (List.replicate (a+e) true) v t →
        ∃ r, Path D s (List.replicate i true) (List.replicate a true) r t := by
  intro a e i large
  have := Nat.pow_le_pow_right (Nat.zero_lt_of_lt D.init.isLt) (by decide : 2 ≤ 3)
  exact quadratic_period D a e i (by omega)

end SmallMachineRank.Tail
