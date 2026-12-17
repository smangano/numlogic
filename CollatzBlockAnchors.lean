import CollatzInverseClock
import CollatzDensityWindows

/-!
# From synchronized intervals to full aligned blocks

Starting anywhere in block j, an interval of length 2H contains the
entire block j+1. If its trajectories meet with equal odd counts, one
visit to 1 certifies that same visit throughout the next block. At most
H different starts are charged to each successor. The last successor
is included explicitly, even when the range of starts ends before it.
-/

namespace CollatzBlockAnchors

open CollatzDescent CollatzSuffixBridge CollatzInverseClock CollatzDensityWindows

/-- All 2H consecutive starts agree on the endpoint and odd count at t. -/
def Sync (x H t : Nat) : Prop :=
  ∀ d < 2*H, Balanced x (x+d) t

/-- Adding a common multiple of 2^t preserves synchronization. The new
meeting point can differ from the old one. -/
theorem sync_lift {x H t : Nat} (h : Sync x H t) (q : Nat) :
    Sync (x + 2^t*q) H t := by
  intro d hd
  obtain ⟨endpoints,counts⟩ := h d hd
  rw [show x + 2^t*q + d = x + d + 2^t*q by omega]
  simp only [Balanced,iterate_add_pow_mul,oddCount_add_pow_mul,endpoints,counts,
    and_self]

/-- All ordinary visit times agree, including the case of no visits. -/
theorem sync_visits {x H t : Nat} (size : 2^t ≤ x) (h : Sync x H t)
    {d : Nat} (hd : d < 2*H) (v : Nat) : Visits x v ↔ Visits (x+d) v :=
  balanced_visits_iff size (by omega) (h d hd) v

private theorem cover_next {x H j : Nat} (lo : j*H ≤ x) (hi : x < (j+1)*H)
    {r : Nat} (hr : r < H) : ∃ d < 2*H, x+d = (j+1)*H+r := by
  rw [Nat.succ_mul j H] at hi ⊢
  exact ⟨j*H+H+r-x, by omega, by omega⟩

/-- A synchronized anchor belongs to block j. Every member of the next
aligned block shares its complete set of visit times. -/
theorem next_block_visits {x H j t : Nat} (lo : j*H ≤ x) (hi : x < (j+1)*H)
    (size : 2^t ≤ x) (h : Sync x H t) {r : Nat} (hr : r < H) (v : Nat) :
    Visits x v ↔ Visits ((j+1)*H+r) v := by
  obtain ⟨d,hd,eq⟩ := cover_next lo hi hr
  rw [← eq]
  exact sync_visits size h hd v

/-- Count marked starts in b consecutive blocks beginning at block a.
The b successors begin at a+1 and include the guard block a+b. The
assumption only applies to marked starts in the specified range. -/
theorem anchor_bound (marked label : Nat → Bool) (a b H : Nat)
    (covers : ∀ x, a*H ≤ x → x < (a+b)*H → marked x = true →
      ∀ d < 2*H, label (x+d) = true) :
    tally marked (a*H) (b*H) ≤ H * tally (fullBlock label H) (a+1) b := by
  induction b with
  | zero => simp [tally]
  | succ b ih =>
    have prior := ih (fun x lo hi hx =>
      covers x lo (by rw [← Nat.add_assoc,Nat.succ_mul]; omega) hx)
    have last : tally marked ((a+b)*H) H ≤
        H * (if fullBlock label H (a+1+b) then 1 else 0) := by
      by_cases empty : tally marked ((a+b)*H) H = 0
      · rw [empty]; exact Nat.zero_le _
      obtain ⟨i,hi,mark⟩ := has_label marked ((a+b)*H) H (by omega)
      have low : a*H ≤ (a+b)*H+i := by rw [Nat.add_mul]; omega
      have high : (a+b)*H+i < (a+b+1)*H := by rw [Nat.succ_mul]; omega
      have full : tally label ((a+b+1)*H) H = H := by
        apply (tally_full_iff _ _ _).mpr
        intro r hr
        obtain ⟨d,hd,eq⟩ := cover_next (Nat.le_add_right _ _) high hr
        rw [← eq]
        exact covers _ low (by rwa [← Nat.add_assoc]) mark d hd
      rw [show a+1+b = a+b+1 by omega]
      simpa [fullBlock,full] using tally_le marked ((a+b)*H) H
    rw [Nat.succ_mul,tally_add,← Nat.add_mul,tally,Nat.mul_add]
    exact Nat.add_le_add prior last

/-- A marked seed has a visit by D and a synchronized interval. Each
successor certified this way is wholly fast with the same deadline. -/
theorem fast_anchor_bound (marked fast : Nat → Bool) (a b H t D : Nat)
    (spec : ∀ x, fast x = true ↔ ∃ v ≤ D, Visits x v)
    (anchors : ∀ x, a*H ≤ x → x < (a+b)*H → marked x = true →
      2^t ≤ x ∧ Sync x H t ∧ fast x = true) :
    tally marked (a*H) (b*H) ≤ H * tally (fullBlock fast H) (a+1) b := by
  apply anchor_bound
  intro x lo hi hx d hd
  obtain ⟨size,sync,hit⟩ := anchors x lo hi hx
  obtain ⟨v,deadline,visit⟩ := (spec x).mp hit
  exact (spec _).mpr ⟨v,deadline,(sync_visits size sync hd v).mp visit⟩

/-- An unaligned quartet. Each of 355 through 358 reaches 38 at
shortcut 8 with three odd ticks. -/
theorem sync_355 : Sync 355 2 8 := by
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> unfold Balanced <;> decide

/-- The successor block {356,357} visits 1 at ordinary time 32. -/
theorem successor_355 {r : Nat} (hr : r < 2) : Visits (356+r) 32 := by
  have hit : Visits 355 32 := ⟨23,by decide,by decide⟩
  exact (next_block_visits (j := 177) (by decide) (by decide) (by decide)
    sync_355 hr 32).mp hit

set_option maxRecDepth 4096 in
/-- A length-16 block whose lower 22-bit patterns work at every width. -/
theorem aligned_sixteen (q i : Nat) (hi : i < 16) :
    iterate (831152 + 2^22*q + i) 22 = 11702 + 59049*q ∧
    oddCount (831152 + 2^22*q + i) 22 = 10 := by
  have table : ∀ j : Fin 16, iterate (831152 + j.val) 22 = 11702 ∧
      oddCount (831152 + j.val) 22 = 10 := by decide +kernel
  have fact : iterate (831152 + i) 22 = 11702 ∧ oddCount (831152 + i) 22 = 10 :=
    table ⟨i,hi⟩
  rw [show 831152 + 2^22*q + i = 831152 + i + 2^22*q by omega,
      iterate_add_pow_mul,oddCount_add_pow_mul,fact.1,fact.2]
  exact ⟨rfl,rfl⟩

set_option maxRecDepth 4096 in
/-- With high part one, every member reaches 1 by ordinary step 113. -/
theorem sixteen_visit (i : Nat) (hi : i < 16) : Visits (5025456 + i) 113 := by
  have h : Balanced 5025456 (5025456+i) 22 := by
    have base := aligned_sixteen 1 0 (by decide)
    have next := aligned_sixteen 1 i hi
    exact ⟨base.1.trans next.1.symm,base.2.trans next.2.symm⟩
  exact (balanced_visits_iff (by decide) (by omega) h 113).mp
    ⟨78, by decide +kernel, by decide +kernel⟩

private theorem trapped {P : Nat → Prop} {x : Nat} (start : P x)
    (closed : ∀ y, P y → P (step y)) (t : Nat) : P (iterate x t) := by
  induction t generalizing x with
  | zero => exact start
  | succ t ih => exact ih (closed x start)

/-- Two disjoint inverse trees on the *same* positive Collatz map. -/
theorem incompatible_targets (x a b : Nat)
    (left : iterate x a = 5) (right : iterate x b = 85) : False := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [CollatzRunDescent.iterate_add_steps,left] at right
    have inside := trapped (P := fun y => y = 5 ∨ y = 8 ∨ y = 4 ∨ y = 2 ∨ y = 1)
      (x := 5) (by decide) (by
        intro y hy
        rcases hy with rfl|rfl|rfl|rfl|rfl <;> decide) r
    rw [right] at inside
    omega
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [CollatzRunDescent.iterate_add_steps,right] at left
    have inside := trapped (P := fun y => y = 85 ∨ y = 128 ∨ y = 64 ∨ y = 32 ∨
        y = 16 ∨ y = 8 ∨ y = 4 ∨ y = 2 ∨ y = 1)
      (x := 85) (by decide) (by
        intro y hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) r
    rw [left] at inside
    omega

end CollatzBlockAnchors
