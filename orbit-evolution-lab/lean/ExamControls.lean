import D222dWindow
import D222cCheck

/-!
# Three calibration rules for the offline examiner

Each rule receives the scanner number and an integer matrix. Its Boolean is
a sufficient check, and its conclusion quantifies over every start and tick.
The witnesses contain no Lean declarations or proofs.
-/

namespace ExamControls
open SmallMachineSlow SmallMachineGrowth SmallMachinePump OELPrice

private abbrev Data := List (List Int)

/- Price and combined rules share a reader, a stride and a list of suffix
   credits. Bad encodings that decode to a reader still have to pass the same
   universal proof. There are no assumptions on the supplied integers. -/
private def stride (d : Data) := ((d[0]?.getD [])[0]?.getD 0).toNat

private def reader (d : Data) : Reader :=
  ⟨(d[1]?.getD []).map Int.toNat, (d[2]?.getD []).map Int.toNat,
    (d[3]?.getD []).map Int.toNat⟩

private def node : List Int → Node
  | a :: t :: hz :: z :: hp :: p :: wires =>
    ⟨wires.map (fun q => Fin.ofNat 3 q.toNat), a.toNat, t.toNat,
      if hz == 1 then [z] else [], if hp == 1 then [p] else []⟩
  | _ => ⟨[], 0, 0, [], []⟩

private def credits (d : Data) := (d.drop 4).map node

def priceCheck (c : Nat) (d : List (List Int)) : Bool :=
  decide (OELPrice.Valid c (stride d) (reader d) (credits d))

theorem priceSound : ∀ c d, priceCheck c d = true →
    ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b := by
  intro c d h
  have ok : OELPrice.Valid c (stride d) (reader d) (credits d) := of_decide_eq_true h
  exact D222d.Window.ceiling
    (D222d.Direct.window ⟨ok.2.1, ok.nonincrease⟩) ok.2.2.1

/- The first row gives one header per level (root index + 1024 times the
   number of following 32-node chunks). Each node packs three ten-bit child
   indices. Index zero is empty. The initial layer contains empty and leaf.
   Chunking keeps repeated lookups small during kernel reduction. -/
open D222c

private def lookup (lower : List (List Trie)) (i : Nat) : Trie :=
  if i == 0 then .empty else ((lower[i/32]?.getD [])[i%32]?).getD .empty

private def expand (lower : List (List Trie)) (k : Int) : Trie :=
  let a := k.toNat
  .node (lookup lower (a%1024)) (lookup lower (a/1024%1024)) (lookup lower (a/1048576))

private def layers : List Int → Data → List (List Trie) → List Trie
  | [], _, _ => []
  | k :: ks, rows, lower =>
    let n := k.toNat / 1024
    let ts := (rows.take n).map (List.map (expand lower))
    lookup ts (k.toNat%1024) :: layers ks (rows.drop n) ts

private def tree (d : Data) : Nat → Trie
  | 0 => .leaf
  | i+1 => (layers (d.headD []) d.tail [[.empty, .leaf]])[i]?.getD .empty

private def guards (d : Data) : List (Option Nat) := List.replicate (d.headD []).length (some 0)

private def Block (c : Nat) (d : Data) : Prop :=
  Flushes c ∧ (guards d)[0]? = some (some 0) ∧
  (∀ i : Fin (guards d).length, covers c (tree d i.val) (tree d (i.val+1)) true = true) ∧
  covers c (tree d (guards d).length) (tree d (guards d).length) false = true ∧
  valid c (guards d) (tree d (guards d).length) = true

private instance (c : Nat) (d : Data) : Decidable (Block c d) := by
  unfold Block
  infer_instance

def blockCheck (c : Nat) (d : List (List Int)) : Bool := decide (Block c d)

theorem blockSound : ∀ c d, blockCheck c d = true →
    ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b := by
  intro c d h
  obtain ⟨hf, hz, grow, closed, ok⟩ : Block c d := of_decide_eq_true h
  exact D222c.ceiling hz (preserve hf _ hz (tree d) rfl grow closed ok)

/- For each m-bit input residue choose one of the earlier prices. The
   choice need not work on other residues. At index i a column has lost
   i bits, leaving exactly m−i known low bits for a restricted price root. -/
private def Root (c g : Nat) (r : Reader) (tab : List Node) (p : Nat) : Prop :=
  price r 0 (run c p g) ≤ price r 0 p ∧
    ∃ q ∈ tab, q.wires = start c p g ∧ q.a = (takePrice r g 0 p).1 ∧ q.t = 0 ∧
      ∀ w ∈ q.zero ++ q.pos, w ≤ ((takePrice r g 0 p).2 : Int)

private instance (c g : Nat) (r : Reader) (tab : List Node) (p : Nat) :
    Decidable (Root c g r tab p) := by
  unfold Root
  infer_instance

private theorem root_bound {c g : Nat} {r : Reader} {tab : List Node}
    (hf : Flushes c) (cl : OELPrice.Closed c r tab) (x : Nat)
    (h : Root c g r tab (x%2^g)) : price r 0 (run c x g) ≤ price r 0 x := by
  by_cases hs : x < 2^g
  · rw [Nat.mod_eq_of_lt hs] at h
    exact h.1
  let p := x % 2^g
  let u := x / 2^g
  have hp : p < 2^g := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_not_gt hs) (Nat.two_pow_pos _)
  obtain ⟨q, hq, hw, ha, ht, init⟩ := h.2
  obtain ⟨w, hm, hb⟩ := cl.bound hf u hu q hq
  have hw' : w ∈ q.zero ++ q.pos := by
    rw [List.mem_append]
    unfold Node.cap at hm
    split at hm <;> simp [hm]
  have := init w hw'
  rw [hw, ha, ht] at hb
  have repr : x = p + 2^g*u := (Nat.mod_add_div ..).symm
  rw [repr, start_eq hf, Nat.div_eq_of_lt hp, Nat.zero_add, take_eq r _ _ _ _ hp hu]
  unfold p
  omega

private theorem residue {c i m : Nat} (hf : Flushes c) (x : Nat) (hi : i ≤ m) :
    run c x i % 2^(m-i) = run c (x%2^m) i % 2^(m-i) := by
  let p := x%2^m
  have hp : p/2^i < 2^(m-i) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hi]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have common (u : Nat) : run c (p + 2^i*(2^(m-i)*u)) i % 2^(m-i) =
      (split c (m-i) (start c p i) (p/2^i)).2 := by
    obtain ⟨lt, eq⟩ := split_eq hf (m-i) (start c p i) (p/2^i) u hp
    rw [start_eq hf, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have eq := (common (x/2^m)).trans (common 0).symm
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hi, Nat.mul_zero, Nat.mul_zero,
      Nat.add_zero] at eq
  simpa only [p, Nat.mod_add_div] using eq

private def Combined (c m : Nat) (r : Reader) (tab : List Node) : Prop :=
  Flushes c ∧ 0 < m ∧ (∀ k ∈ r.charges, 0 < k) ∧ OELPrice.Closed c r tab ∧
  ∀ p ∈ List.range (2^m), ∃ i ∈ List.range m, Root c (m-i) r tab (run c p i % 2^(m-i))

private instance (c m : Nat) (r : Reader) (tab : List Node) :
    Decidable (Combined c m r tab) := by
  unfold Combined
  infer_instance

def combinedCheck (c : Nat) (d : List (List Int)) : Bool :=
  decide (Combined c (stride d) (reader d) (credits d))

private theorem combined_window {c m : Nat} {r : Reader} {tab : List Node}
    (ok : Combined c m r tab) : D222d.Window c m r := by
  obtain ⟨hf, hm, _, cl, roots⟩ := ok
  refine ⟨hm, fun x => ?_⟩
  obtain ⟨i, hi, root⟩ := roots (x%2^m) (List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  have lt := List.mem_range.mp hi
  rw [← residue hf x (Nat.le_of_lt lt)] at root
  have bound := root_bound hf cl _ root
  rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt lt)] at bound
  exact ⟨i, lt, bound⟩

theorem combinedSound : ∀ c d, combinedCheck c d = true →
    ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b := by
  intro c d h
  have ok : Combined c (stride d) (reader d) (credits d) := of_decide_eq_true h
  exact (combined_window ok).ceiling ok.2.2.1

end ExamControls
