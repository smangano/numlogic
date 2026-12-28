import SmallMachine1494LookaheadStripe

/-!
# Check a packed inverse image against the local 1494 projection

The low and high stripe at each stage correspond to the two possible
values of the initial boundary bit. The shift within a stripe selects
the final boundary bit. Every allowed child tag is included.
-/

namespace SmallMachine1494Symbolic.Delay.Packed
open SmallMachineSlow SmallMachine1494Lift

private theorem single {d : Nat} {s t : Boundary} {p : Tag} :
    Cross (d+1) s [p] t ↔
      ∃ u, parity u = s 0 ∧ projectTag u (t 0) = p ∧
        Cross d (fun i => s (i+1)) [u] (fun i => t (i+1)) := by
  constructor
  · rintro ⟨v,f,g,c⟩
    match v with
    | [] => simp [project] at g
    | [u] => exact ⟨u,f,(List.cons.inj g).1,c⟩
    | _ :: _ :: _ => simp [project] at g
  · rintro ⟨u,f,g,c⟩
    exact ⟨[u],f,by simp [project,initial,g],c⟩

private theorem step_bit (d h : Nat) (q : Tag → Nat) (p : Tag)
    {i a : Nat} (hi : i < 2^d) (ha : a < h) (b : Bit) :
    (step d h q p).testBit (2*h*i+a+h*b.val) = true ↔
    ∃ (u : Tag) (r : Bit), parity u = b ∧ projectTag u r = p ∧
      (q u).testBit (2*h*i+a+h*r.val) = true := by
  have rules (P : Tag → Bit → Prop) :
      (∃ u r, P u r) ↔
      (P 0 0 ∨ P 0 1) ∨ (P 1 0 ∨ P 1 1) ∨ (P 2 0 ∨ P 2 1) ∨ (P 3 0 ∨ P 3 1) := by
    have two (Q : Bit → Prop) : (∃ r, Q r) ↔ Q 0 ∨ Q 1 := by
      constructor
      · rintro ⟨r,g⟩
        rcases ((by decide +kernel : ∀ r : Bit, r = 0 ∨ r = 1) r) with rfl|rfl <;> simp [g]
      · rintro (g|g)
        · exact ⟨0,g⟩
        · exact ⟨1,g⟩
    simp only [two]
    constructor
    · rintro ⟨u,g⟩
      rcases ((by decide +kernel : ∀ u : Tag, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) u) with rfl|rfl|rfl|rfl <;> simp [g]
    · rintro (g|g|g|g)
      · exact ⟨0,g⟩
      · exact ⟨1,g⟩
      · exact ⟨2,g⟩
      · exact ⟨3,g⟩
  rw [rules]
  have up : h + (2*h*i+a) = 2*h*i+a+h := Nat.add_comm _ _
  rcases ((by decide +kernel : ∀ p : Tag, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p) with rfl|rfl|rfl|rfl <;>
    rcases ((by decide +kernel : ∀ b : Bit, b = 0 ∨ b = 1) b) with rfl|rfl <;>
    simp +decide [step,merge_low d h _ _ hi ha,merge_high d h _ _ hi ha,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_or,up]

theorem rows_spec (d h m : Nat) (p : Tag) (s : Boundary) {a : Nat} (ha : a < h) :
    (rows d h m p).testBit (h * pack d s + a) = true ↔
    ∃ t, Cross d s [p] t ∧ m.testBit (h * pack d t + a) = true := by
  induction d generalizing h p s a with
  | zero => simp [rows,pack,Cross]
  | succ d ih =>
    have idx (s : Boundary) :
        h * pack (d+1) s + a = 2*h * pack d (fun i => s (i+1)) + a + h*(s 0).val := by
      rw [pack,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm h 2,Nat.add_right_comm]
    rw [rows, idx, step_bit d h _ p (pack_lt d _) ha]
    have room (r : Bit) : a + h*r.val < 2*h := by
      rcases ((by decide +kernel : ∀ r : Bit, r = 0 ∨ r = 1) r) with rfl|rfl <;> simp <;> omega
    constructor
    · rintro ⟨u,r,b,eq,ok⟩
      rw [Nat.add_assoc] at ok
      obtain ⟨z,g,mem⟩ := (ih _ u _ (room r)).mp ok
      let t : Boundary := fun i => Nat.casesOn i r z
      exact ⟨t,single.mpr ⟨u,b,eq,g⟩, by rw [idx,Nat.add_assoc]; exact mem⟩
    · rintro ⟨t,c,mem⟩
      obtain ⟨u,b,eq,g⟩ := single.mp c
      refine ⟨u,t 0,b,eq,?_⟩
      rw [Nat.add_assoc]
      rw [idx,Nat.add_assoc] at mem
      exact (ih _ u _ (room _)).mpr ⟨_,g,mem⟩

end SmallMachine1494Symbolic.Delay.Packed
